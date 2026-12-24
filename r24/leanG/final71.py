#!/usr/bin/env python3
"""Convierte los 151 certificados en teoremas de Lean y monta el resultado para 71 puntos.

  python3 final71.py PROYECTO CERTIFICADOS [--jobs 3] [--ligera] [--nucleo] [--con-f] [--repetir]

PROYECTO es la carpeta lean/ de Ali Uyar donde ya se ha ejecutado `check.py PROYECTO`.
CERTIFICADOS es la carpeta que llena `../genG/hacer_certificados.py`.

1. Compila `CheckG.lean` y una biblioteca nativa con el comprobador (solo por velocidad).
2. Por caso, genera y compila `GCert/Gk_h.lean`: el certificado y `theorem gk_h : GenG.Unsat k h`.
   Lo anota en CERTIFICADOS/casos_lean.jsonl. Al relanzar no repite un caso si coinciden las
   huellas SHA-256 de su módulo compilado, su fuente, su certificado, `GenG`, `CheckG` y Lean.
3. `All151`: los 151 casos juntos.
4. Según las opciones, una o varias versiones del teorema final, todas repasadas con leanchecker
   (también los módulos de los casos):
   --ligera   Final71N: T24 también por evaluación nativa (hace falta ES7/Data/T24.*).
   --nucleo   Final71: T24 por el núcleo, con `ES7.Terminal` de Uyar (unos 16 GB).
   --con-f    Final71F: T24 y F3 a F11 por el núcleo (decenas de GB).
   --repetir  vuelve a ejecutar todas las evaluaciones nativas desde el teorema final.
Se detiene al primer error. No cambia ninguna fuente de Uyar.
"""
import argparse, hashlib, json, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
AQUI = Path(__file__).resolve().parent; GEN = AQUI.parent / "genG"
sys.path.insert(0, str(AQUI.parent)); import uno_r24
CASOS = [(k, h) for k in range(19) for h in uno_r24.rango_h(k)]
assert len(CASOS) == 151


def huella(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for b in iter(lambda: fh.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("proyecto", type=Path); ap.add_argument("certificados", type=Path)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--solo", nargs="*", help="solo estos casos (para probar)")
    ap.add_argument("--ligera", action="store_true"); ap.add_argument("--nucleo", action="store_true")
    ap.add_argument("--con-f", action="store_true"); ap.add_argument("--repetir", action="store_true")
    ap.add_argument("--borrar-cert", action="store_true", help="borrar cada .cert ya incluido en su .olean")
    a = ap.parse_args()
    P, C = a.proyecto.resolve(), a.certificados.resolve()
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    lib = P / ".lake/build/lib/lean"; tmp = C / "lean"; (tmp / "GCert").mkdir(parents=True, exist_ok=True)
    (lib / "GCert").mkdir(parents=True, exist_ok=True)

    def corre(*cmd, salida=False):
        print("+", *cmd, flush=True)
        r = subprocess.run([str(x) for x in cmd], cwd=P, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.stdout.strip():
            print(r.stdout.rstrip(), flush=True)
        if r.returncode:
            raise SystemExit(f"ERROR: código {r.returncode}")
        return r.stdout

    # 1. Comprobador y biblioteca nativa
    if not (lib / "GenG.olean").exists() or not (lib / "ES7/GRealise.olean").exists():
        raise SystemExit("Falta ejecutar antes: python3 check.py PROYECTO")
    env = json.loads(subprocess.run(["lake", "env", sys.executable, "-c",
          "import os,json;print(json.dumps({k:os.environ[k] for k in ('LEAN_PATH','PATH') if k in os.environ}))"],
          cwd=P, capture_output=True, text=True, check=True).stdout.strip().splitlines()[-1])
    pre = Path(subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=P, capture_output=True, text=True, check=True).stdout.strip())
    corre("lake", "env", "lean", f"--root={GEN}", "-o", tmp / "GenG.olean", "-c", tmp / "GenG.c", GEN / "GenG.lean")
    if huella(tmp / "GenG.olean") != huella(lib / "GenG.olean"):
        raise SystemExit("GenG.olean no sale de este GenG.lean. Repite: python3 check.py PROYECTO")
    corre("lake", "env", "lean", f"--root={GEN}", "-o", lib / "CheckG.olean", "-c", tmp / "CheckG.c", GEN / "CheckG.lean")
    so = tmp / ("libCheckG.dylib" if sys.platform == "darwin" else "libCheckG.so")
    r = subprocess.run([str(pre / "bin/leanc"), "-O3", "-fPIC", "-DLEAN_EXPORTING", "-Dmain=geng_main", "-shared",
                        "-o", str(so), str(tmp / "CheckG.c"), str(tmp / "GenG.c")], capture_output=True, text=True)
    nativa = [f"--load-dynlib={so}"] if r.returncode == 0 else []
    print("biblioteca nativa:", "sí" if nativa else "no, se usará el intérprete (más lento)\n" + r.stderr[-800:], flush=True)

    # 2. Un módulo por caso
    base = hashlib.sha256(" ".join([
        subprocess.run([str(pre / "bin/lean"), "--version"], capture_output=True, text=True, check=True).stdout.strip(),
        huella(lib / "GenG.olean"), huella(lib / "CheckG.olean")]).encode()).hexdigest()
    log = C / "casos_lean.jsonl"; cerrojo = threading.Lock(); fallo = threading.Event()
    hechos = {r["caso"]: r for r in map(json.loads, open(log))} if log.exists() else {}

    def caso(c):
        n = "G%d_%d" % c; dest = lib / "GCert" / f"{n}.olean"; cert = C / f"{n}.cert"
        src = tmp / "GCert" / f"{n}.lean"
        texto = f"""import CheckG
namespace GCert
def c{c[0]}_{c[1]} : String := include_str {json.dumps(str(cert))}
theorem g{c[0]}_{c[1]} : GenG.Unsat {c[0]} {c[1]} :=
  GenG.checkS_sound (cert := c{c[0]}_{c[1]}) (by native_decide)
end GCert
#print axioms GCert.g{c[0]}_{c[1]}
"""
        fuente = hashlib.sha256(texto.encode()).hexdigest()
        v = hechos.get(n)
        if v and v.get("base") == base and v.get("fuente_sha256") == fuente and dest.exists() and \
                huella(dest) == v.get("olean_sha256") and (not cert.exists() or huella(cert) == v["cert_sha256"]):
            return True
        if fallo.is_set():
            return False
        if not cert.exists():
            print("FALTA el certificado", n, flush=True); return False
        src.write_text(texto); hc = huella(cert)
        t = time.time()
        r = subprocess.run([str(pre / "bin/lean"), *nativa, f"--root={tmp}", "-o", str(dest), str(src)], cwd=P,
                           env={**os.environ, **env}, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        ok = r.returncode == 0 and "sorry" not in r.stdout and "error" not in r.stdout
        reg = dict(caso=n, ok=ok, segundos=round(time.time() - t, 1), cert_B=cert.stat().st_size, cert_sha256=hc,
                   olean_B=dest.stat().st_size if dest.exists() else None,
                   olean_sha256=huella(dest) if dest.exists() else None, fuente_sha256=fuente, base=base, salida=" ".join(r.stdout.split())[:600])
        with cerrojo:
            print(json.dumps(reg, ensure_ascii=False), flush=True)
            if ok:
                with open(log, "a") as fh:
                    fh.write(json.dumps(reg, ensure_ascii=False) + "\n")
        if not ok:
            fallo.set()
            if dest.exists():
                dest.unlink()
        elif a.borrar_cert:
            cert.unlink()
        return ok

    casos = [c for c in CASOS if not a.solo or "G%d_%d" % c in a.solo]
    with ThreadPoolExecutor(a.jobs) as ex:
        v = list(ex.map(caso, casos))
    print(f"CASOS EN LEAN: {sum(v)} de {len(casos)}", flush=True)
    if not all(v):
        raise SystemExit("Faltan casos o alguno ha fallado")
    if a.solo:
        return

    # 3. Los 151 juntos
    def modulo(m, *extra, raiz=AQUI):
        corre("lake", "env", "lean", *extra, f"--root={raiz}", "-o", lib / f"{m}.olean", raiz / f"{m}.lean")

    modulo("ES7/AuditG"); corre("lake", "env", "lean", f"--root={AQUI}", AQUI / "VerifyAudit.lean")
    modulo("ES7/AllG"); modulo("All151")
    listos = ["CheckG", *("GCert.G%d_%d" % c for c in CASOS), "ES7.AllG", "All151"]

    # 4. Versiones del teorema final
    if a.ligera:
        plan = P / "ES7/Data/T24.bin"
        if not plan.exists():
            raise SystemExit("Falta ES7/Data/T24.bin (está en el archivo de planes de Uyar)")
        subprocess.run(["cc", "-O2", "-o", str(tmp / "plan_a_cert"), str(AQUI / "plan_a_cert.c")], check=True)
        subprocess.run([str(tmp / "plan_a_cert"), str(plan), str(tmp / "T24.cert")], check=True)
        (tmp / "GCert/T24.lean").write_text(f"""import ES7.NativeRUP
import ES7.T24.Input
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| NativeRUP.declare `ES7.T24 {json.dumps(str(plan))}
def ES7.T24.cert : String := include_str {json.dumps(str(tmp / "T24.cert"))}
theorem ES7.T24.unsat_native (v : Nat → Prop) (h : ES7.T24.Inputs v) : False :=
  NativeRUP.sound (bs := ES7.T24.rows) (cert := ES7.T24.cert) (by native_decide) (ES7.T24.rows_ok v h)
#print axioms ES7.T24.unsat_native
""")
        corre("lake", "build", "ES7.TerminalModel")
        modulo("ES7/NativeRUP"); modulo("GCert/T24", *nativa, raiz=tmp)
        modulo("ES7/TerminalN"); modulo("Final71N")
        print("COTA 71, VERSIÓN LIGERA: COMPILADA (152 evaluaciones nativas)", flush=True)
        listos += ["ES7.NativeRUP", "GCert.T24", "ES7.TerminalN", "Final71N"]
    if a.nucleo or a.con_f:
        corre("lake", "build", "ES7.Terminal"); modulo("Final71")
        print("COTA 71 CON T24 POR EL NÚCLEO: COMPILADA (151 evaluaciones nativas)", flush=True)
        listos += ["Final71"]
    if a.con_f:
        for h in range(3, 12):
            corre("lake", "build", f"ES7.F{h}"); corre("lake", "build", f"ES7.EncodeF{h}")
        modulo("FullG"); modulo("Final71F")
        print("COTA 71 CON T24 Y F3 A F11 POR EL NÚCLEO: COMPILADA (142 evaluaciones nativas)", flush=True)
        listos += ["FullG", "Final71F"]
    for m in listos:  # de uno en uno, para no agotar la memoria
        corre("lake", "env", "leanchecker", "-v", m)
    print(f"LEANCHECKER: {len(listos)} módulos sin errores", flush=True)
    if a.repetir and listos[-1].startswith("Final71"):
        suf = listos[-1][len("Final71"):]
        (tmp / "Repetir.lean").write_text(f"import {listos[-1]}\n#native_recheck ES7.erdos_szekeres_seven_71{suf}\n")
        corre("lake", "env", "lean", *nativa, tmp / "Repetir.lean")


if __name__ == "__main__":
    main()
