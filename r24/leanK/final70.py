#!/usr/bin/env python3
"""Certificados de las 24 fórmulas de `KeptUnsat` y montaje del teorema para 70 puntos.

  python3 final70.py PROYECTO --cadical RUTA [--jobs 6] [--lean-jobs 2] [--solo S24_4 ...]
                     [--sin-lean] [--borrar-cert] [--repetir] [--sin-final] [--trozo BYTES]

PROYECTO es la carpeta lean/ de Ali Uyar donde `../leanG/final71.py --ligera` ya compiló Final71N
(hacen falta All151 y ES7.TerminalN). Los certificados van a PROYECTO/../certs70 (o --salida).

1. Compila `../genM` (Sym, GenM, GenA, GenD, ExportM), el exportador de fórmulas y una biblioteca
   nativa con el comprobador (solo por velocidad).
2. Por fórmula: el CNF lo escribe el exportador compilado desde Lean; CaDiCaL --lrat;
   `empaquetar_lrat` (de `../genG`) lo recorta; el módulo `KCert/X.lean` contiene el certificado y
   `theorem KCert.X : Sym.Unsat (...)`. Se anota en SALIDA/kcert.jsonl. Al relanzar no repite un
   módulo si coinciden las huellas SHA-256 del compilado, su fuente, su certificado, los
   generadores y Lean. Si una fórmula sale satisfacible lo dice, guarda la solución en
   SALIDA/X.modelo y no empieza ninguna más.
3. Compila `ES7/` (de SymGood a Final70), KeptAll, `../leanG/ES7/AuditG` y Final70N, y los repasa
   con leanchecker.
Un certificado de más de 600 MB se parte en trozos de 500 MB (`../genM/partir_cert.c`), cada uno en su
módulo `KCert/X_pN.lean`, y lo comprueba `Sym.checkL` (`../genM/SymL.lean`), que los lee uno tras otro.
Así ningún Lean pide más de unos 5 GB, por grande que sea el certificado. En Linux el guion espera a que
haya memoria libre antes de abrir otro. `--solo` se puede usar con el paso `--sin-lean` aún en marcha, en
la misma carpeta: los ejecutables se sustituyen de una vez y nunca quedan a medias.
Nada de esto es de confianza salvo Lean. No cambia ninguna fuente de Uyar.
"""
import argparse, hashlib, json, os, shutil, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

AQUI = Path(__file__).resolve().parent
GENM = AQUI.parent / "genM"
GENG = AQUI.parent / "genG"
LEANG = AQUI.parent / "leanG"
MODULOS = ["SymGood", "PassD", "PassBound", "Equality", "SelM", "SelPoints", "SelRead", "SelFirst",
           "SelRealise", "ArmY", "SelMake", "TerminalSame", "Kept45", "Final70"]
FORMULAS = ([("S", 20, 0)] + [("S", 24, h) for h in range(4, 12)] + [("Y", 0, 12)] +
            [("C", 23, x) for x in range(4, 7)] + [("M", 23, h) for h in range(3, 12)] +
            [("Dc", 12, 12), ("Dt", 12, 12)])
assert len(FORMULAS) == 24


def huella(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for b in iter(lambda: fh.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


def memoria_libre():
    """Bytes disponibles en Linux; None si el sistema no lo dice."""
    try:
        return next(int(l.split()[1]) * 1024 for l in open("/proc/meminfo") if l.startswith("MemAvailable"))
    except (OSError, StopIteration):
        return None


def nombre(t, s, h):
    return f"{t}{s}_{h}"


def expresion(t, s, h):
    if t == "Y":
        return "GenA", f"GenA.blocks ⟨false, {h}⟩"
    if t in ("Dc", "Dt"):
        return "GenD", f"GenD.blocks ⟨{s}, {h}, {'true' if t == 'Dc' else 'false'}⟩"
    return "GenM", f"GenM.blocks ⟨.{t}, {s}, {h}⟩"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("proyecto", type=Path)
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--salida", type=Path)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--lean-jobs", type=int, default=2)
    ap.add_argument("--solo", nargs="*", help="solo estas fórmulas, sin montar el final")
    ap.add_argument("--borrar-cert", action="store_true", help="borrar cada .cert ya incluido en su .olean")
    ap.add_argument("--repetir", action="store_true", help="repetir al final todas las evaluaciones nativas")
    ap.add_argument("--sin-final", action="store_true", help="solo los certificados y sus módulos")
    ap.add_argument("--sin-lean", action="store_true", help="solo los certificados, sin ningún módulo de Lean")
    ap.add_argument("--trozo", type=int, default=5 * 10**8, help="bytes de cada trozo de un certificado grande")
    a = ap.parse_args()
    P = a.proyecto.resolve()
    C = (a.salida or P.parent / "certs70").resolve()
    lib = P / ".lake/build/lib/lean"; tmp = C / "lean"
    for d in (tmp / "KCert", lib / "KCert", lib / "ES7"):
        d.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")

    def corre(*cmd, cwd=P):
        print("+", *cmd, flush=True)
        r = subprocess.run([str(x) for x in cmd], cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.stdout.strip():
            print(r.stdout.rstrip(), flush=True)
        if r.returncode:
            raise SystemExit(f"ERROR: código {r.returncode}")
        return r.stdout

    def enlaza(destino, *cmd):
        """`cmd` escribe `destino` con otro nombre y se sustituye de una vez: puede haber otro guion usándolo."""
        nuevo = f"{destino}.nuevo"
        corre(*cmd[:1], "-o", nuevo, *cmd[1:])
        os.replace(nuevo, destino)

    need = [lib / "ES7/AllG.olean", lib / "All151.olean", lib / "ES7/TerminalN.olean"]
    if not a.solo and not a.sin_final and not a.sin_lean and not all(x.exists() for x in need):
        raise SystemExit("Falta compilar antes Final71N con ../leanG/final71.py --ligera")
    env = json.loads(subprocess.run(["lake", "env", sys.executable, "-c",
          "import os,json;print(json.dumps({k:os.environ[k] for k in ('LEAN_PATH','PATH') if k in os.environ}))"],
          cwd=P, capture_output=True, text=True, check=True).stdout.strip().splitlines()[-1])
    pre = Path(subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=P, capture_output=True,
                              text=True, check=True).stdout.strip())

    # 1. Generadores, exportador y biblioteca nativa
    for m in ("Sym", "SymL", "GenM", "GenA", "GenD", "ExportM"):
        corre("lake", "env", "lean", f"--root={GENM}", "-o", lib / f"{m}.olean", "-c", tmp / f"{m}.c", GENM / f"{m}.lean")
    enlaza(tmp / "exportm", pre / "bin/leanc", "-O2", *(tmp / f"{m}.c" for m in ("Sym", "GenM", "GenA", "GenD", "ExportM")))
    so = tmp / ("libK.dylib" if sys.platform == "darwin" else "libK.so")
    r = subprocess.run([str(pre / "bin/leanc"), "-O3", "-fPIC", "-DLEAN_EXPORTING", "-shared", "-o", f"{so}.nuevo",
                        *(str(tmp / f"{m}.c") for m in ("Sym", "SymL", "GenM", "GenA", "GenD"))], capture_output=True, text=True)
    if r.returncode == 0:
        os.replace(f"{so}.nuevo", so)
    nativa = [f"--load-dynlib={so}"] if r.returncode == 0 else []
    print("biblioteca nativa:", "sí" if nativa else "no, se usará el intérprete (más lento)\n" + r.stderr[-800:], flush=True)
    emp, par = tmp / "empaquetar_lrat", tmp / "partir_cert"
    enlaza(emp, "cc", "-O2", GENG / "empaquetar_lrat.c")
    enlaza(par, "cc", "-O2", GENM / "partir_cert.c")
    ver = subprocess.run([a.cadical, "--version"], capture_output=True, text=True).stdout.strip()

    # 2. Un certificado y un módulo por fórmula
    base = hashlib.sha256(" ".join([
        subprocess.run([str(pre / "bin/lean"), "--version"], capture_output=True, text=True, check=True).stdout.strip(),
        *(huella(lib / f"{m}.olean") for m in ("Sym", "GenM", "GenA", "GenD"))]).encode()).hexdigest()
    base_l = hashlib.sha256((base + huella(lib / "SymL.olean")).encode()).hexdigest()  # con trozos
    log = C / "kcert.jsonl"; cerrojo = threading.Condition(); fallo = threading.Event()
    reservado = [0]; en_lean = []   # disco apartado; memoria pedida por cada Lean abierto

    def abre_lean(pide):
        aviso = 0
        with cerrojo:
            while True:
                libre = memoria_libre()
                if len(en_lean) < a.lean_jobs and (libre is None or libre - sum(en_lean) >= pide + 2 * 10**9):
                    en_lean.append(pide); return
                if len(en_lean) < a.lean_jobs and not en_lean and time.time() - aviso > 600:
                    print(f"espero memoria: hacen falta {(pide + 2e9) / 1e9:.1f} GB y hay {libre / 1e9:.1f}", flush=True)
                    aviso = time.time()
                cerrojo.wait(20)

    hechos = {r["caso"]: r for r in map(json.loads, open(log)) if r.get("ok") and r.get("olean_B")} if log.exists() else {}

    def una(f):
        t, s, h = f; n = nombre(*f); dest = lib / "KCert" / f"{n}.olean"
        F, Pr, Ce, body, Mo = (C / f"{n}.{x}" for x in ("cnf", "lrat", "cert", "body", "modelo"))
        imp, expr = expresion(t, s, h)

        def fuente_de(k):
            """El módulo de la fórmula, con el certificado entero (k = 0) o en k trozos ya compilados."""
            if not k:
                return f"""import {imp}
namespace KCert
def c{n} : String := include_str {json.dumps(str(Ce))}
theorem {n} : Sym.Unsat ({expr}) :=
  Sym.check_sound (cert := c{n}) (by native_decide)
end KCert
#print axioms KCert.{n}
"""
            return f"import {imp}\nimport SymL\n" + "".join(f"import KCert.{n}_p{i}\n" for i in range(k)) + f"""
namespace KCert
theorem {n} : Sym.Unsat ({expr}) :=
  Sym.checkL_sound (certs := [{", ".join(f"c{n}_p{i}" for i in range(k))}]) (by native_decide)
end KCert
#print axioms KCert.{n}
"""

        v = hechos.get(n); k = len(v.get("trozos", [])) if v else 0
        if v and v.get("base") == (base_l if k else base) and dest.exists() and \
                v.get("fuente_sha256") == hashlib.sha256(fuente_de(k).encode()).hexdigest() and \
                huella(dest) == v.get("olean_sha256") and (not Ce.exists() or huella(Ce) == v["cert_sha256"]) and \
                all(d.exists() and huella(d) == x for d, x in
                    ((lib / "KCert" / f"{n}_p{i}.olean", x) for i, x in enumerate(v.get("trozos", [])))):
            return True
        if fallo.is_set():
            return False
        reg = dict(caso=n, cadical=ver, ok=False)
        try:
            if not Ce.exists():
                pide = 6 * 10**9 if t == "M" and h >= 6 else 10**9
                with cerrojo:
                    while reservado[0] and shutil.disk_usage(C)[2] - reservado[0] - pide < 3 * 10**9:
                        cerrojo.wait(30)
                    reservado[0] += pide
                try:
                    nv, nc = subprocess.run([str(tmp / "exportm"), t, str(s), str(h), str(body)], capture_output=True,
                                            text=True, check=True).stdout.split()
                    hh = hashlib.sha256()
                    with open(F, "wb") as o:
                        cab = f"p cnf {nv} {nc}\n".encode(); o.write(cab); hh.update(cab)
                        with open(body, "rb") as fh:
                            for b in iter(lambda: fh.read(1 << 22), b""):
                                o.write(b); hh.update(b)
                    body.unlink()
                    reg.update(variables=int(nv), clausulas=int(nc), sha256=hh.hexdigest())
                    t0 = time.time()
                    r = subprocess.run([a.cadical, "-q", "-w", str(Mo), "--lrat", str(F), str(Pr)], capture_output=True, text=True)
                    reg.update(codigo=r.returncode, solver_s=round(time.time() - t0, 1))
                    if r.returncode == 10:
                        raise RuntimeError(f"SATISFACIBLE: la solución está en {Mo.name}")
                    if Mo.exists():
                        Mo.unlink()
                    if r.returncode != 20:
                        raise RuntimeError("CaDiCaL no ha terminado")
                    reg["prueba_B"] = Pr.stat().st_size
                    e = subprocess.run([str(emp), nc, str(Pr), str(Ce) + ".tmp"], capture_output=True, text=True)
                    reg["empaquetar"] = (e.stdout + e.stderr).strip()[:200]
                    if e.returncode:
                        raise RuntimeError("empaquetar_lrat falla")
                    os.replace(str(Ce) + ".tmp", Ce)
                finally:
                    for x in (F, Pr, Path(str(Ce) + ".tmp")):
                        if x.exists():
                            x.unlink()
                    with cerrojo:
                        reservado[0] -= pide; cerrojo.notify_all()
            hc = huella(Ce); reg.update(cert_B=Ce.stat().st_size, cert_sha256=hc)
            if a.sin_lean:
                reg.update(ok=True)
                reg["fecha"] = time.strftime("%Y-%m-%d %H:%M:%S")
                with cerrojo:
                    print(json.dumps(reg, ensure_ascii=False), flush=True)
                    with open(C / "certificados.jsonl", "a") as fh:
                        fh.write(json.dumps(reg, ensure_ascii=False) + "\n")
                return True

            def compila(m, texto, pide):
                src = tmp / "KCert" / f"{m}.lean"
                src.write_text(texto)
                abre_lean(pide)
                try:
                    r = subprocess.run([str(pre / "bin/lean"), *nativa, f"--root={tmp}", "-o", str(lib / "KCert" / f"{m}.olean"),
                                        str(src)], cwd=P, env={**os.environ, **env}, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                finally:
                    with cerrojo:
                        en_lean.remove(pide); cerrojo.notify_all()
                return r.returncode == 0 and "sorry" not in r.stdout and "error" not in r.stdout, " ".join(r.stdout.split())[:600]

            t1 = time.time(); k = 0; pide = 10**9 + 7 * Ce.stat().st_size // 2
            if Ce.stat().st_size > a.trozo * 6 // 5:
                k = int(subprocess.run([str(par), str(Ce), str(a.trozo), str(C / f"{n}.p")], capture_output=True, text=True,
                                       check=True).stdout.split()[0])
                reg["trozos"] = []
                for i in range(k):
                    T = C / f"{n}.p{i}"
                    ok, salida = compila(f"{n}_p{i}", f"namespace KCert\ndef c{n}_p{i} : String := include_str {json.dumps(str(T))}\nend KCert\n",
                                         10**9 + 7 * T.stat().st_size // 2)
                    if not ok:
                        raise RuntimeError(f"trozo {i}: {salida[:200]}")
                    T.unlink(); reg["trozos"].append(huella(lib / "KCert" / f"{n}_p{i}.olean"))
                pide = min(pide, 5 * 10**9)
            texto = fuente_de(k)
            ok, salida = compila(n, texto, pide)
            reg.update(ok=ok, lean_s=round(time.time() - t1, 1), olean_B=dest.stat().st_size if dest.exists() else None,
                       olean_sha256=huella(dest) if dest.exists() else None, fuente_sha256=hashlib.sha256(texto.encode()).hexdigest(),
                       base=base_l if k else base, salida=salida)
            if not ok and dest.exists():
                dest.unlink()
            if ok and a.borrar_cert:
                Ce.unlink()
        except Exception as x:
            reg["error"] = str(x)[:300]
        reg["fecha"] = time.strftime("%Y-%m-%d %H:%M:%S")
        with cerrojo:
            print(json.dumps(reg, ensure_ascii=False), flush=True)
            with open(log, "a") as fh:
                fh.write(json.dumps(reg, ensure_ascii=False) + "\n")
        if not reg["ok"]:
            fallo.set()
        return reg["ok"]

    lista = [f for f in FORMULAS if not a.solo or nombre(*f) in a.solo]
    lista.sort(key=lambda f: -(f[0] == "M" and f[2] >= 6) * f[2])  # las largas primero
    with ThreadPoolExecutor(a.jobs) as ex:
        v = list(ex.map(una, lista))
    print(f"{'CERTIFICADOS' if a.sin_lean else 'FÓRMULAS EN LEAN'}: {sum(v)} de {len(lista)}", flush=True)
    if not all(v):
        raise SystemExit("Falta alguna fórmula o alguna ha fallado")
    if a.solo or a.sin_final or a.sin_lean:
        return

    # 3. Enlace geométrico y teorema final
    for m in MODULOS:
        corre("lake", "env", "lean", f"--root={AQUI}", "-o", lib / "ES7" / f"{m}.olean", AQUI / "ES7" / f"{m}.lean")
    corre("lake", "env", "lean", f"--root={LEANG}", "-o", tmp / "AuditG.olean", LEANG / "ES7/AuditG.lean")
    shutil.copyfile(tmp / "AuditG.olean", lib / "ES7/AuditG.olean.nuevo")
    os.replace(lib / "ES7/AuditG.olean.nuevo", lib / "ES7/AuditG.olean")
    for m in ("KeptAll", "Final70N"):
        corre("lake", "env", "lean", f"--root={AQUI}", "-o", lib / f"{m}.olean", AQUI / f"{m}.lean")
    print("COTA 70, VERSIÓN LIGERA: COMPILADA (176 evaluaciones nativas)", flush=True)
    trozos = [f"KCert.{r['caso']}_p{i}" for r in {r["caso"]: r for r in map(json.loads, open(log)) if r.get("ok")}.values()
              for i in range(len(r.get("trozos", [])))]
    for m in ["Sym", "SymL", "GenM", "GenA", "GenD"] + [f"ES7.{m}" for m in MODULOS] + trozos + \
             [f"KCert.{nombre(*f)}" for f in FORMULAS] + ["KeptAll", "All151", "GCert.T24", "ES7.TerminalN", "Final70N"]:
        corre("lake", "env", "leanchecker", "-v", m)
    print("LEANCHECKER: SIN ERRORES", flush=True)
    if a.repetir:  # las 151 de G necesitan también su comprobador compilado
        for m in ("GenG", "CheckG"):
            corre("lake", "env", "lean", f"--root={GENG}", "-c", tmp / f"{m}.c", GENG / f"{m}.lean")
        soG = tmp / ("libCheckG.dylib" if sys.platform == "darwin" else "libCheckG.so")
        r = subprocess.run([str(pre / "bin/leanc"), "-O3", "-fPIC", "-DLEAN_EXPORTING", "-Dmain=geng_main", "-shared",
                            "-o", str(soG), str(tmp / "CheckG.c"), str(tmp / "GenG.c")], capture_output=True, text=True)
        if r.returncode == 0:
            nativa.append(f"--load-dynlib={soG}")
        (tmp / "Repetir70.lean").write_text("import Final70N\n#native_recheck ES7.erdos_szekeres_seven_70N\n")
        corre("lake", "env", "lean", *nativa, tmp / "Repetir70.lean")


if __name__ == "__main__":
    main()
