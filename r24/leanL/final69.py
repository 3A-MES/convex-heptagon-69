#!/usr/bin/env python3
"""Certificados de las 50 fórmulas que 69 añade a 70 y montaje del teorema para 69 puntos.

  python3 final69.py PROYECTO --cadical RUTA [--jobs 6] [--lean-jobs 2] [--solo R_6_3_2 ...] [--hasta SEGUNDOS]
                     [--sin-lean] [--borrar-cert] [--repetir] [--sin-final] [--trozo BYTES]

Reutiliza la geometría compilada de leanK, T24, las 151 fórmulas G y 11 KCert.
Para esta ruta se usan S23 y Y12 en la cota del mismo color. Las D12 y M23_12 no hacen falta.
Aquí se hacen, como módulos `LCert.X`:
  S23_h     (h = 3..11)  cota terminal del mismo tipo (`Same23Unsat`; Y0_12 ya está en KCert)
  KR_h_m                 h altos y m marcas, con la regla de alternancia: (3..5, 4), (3..6, 5), (3..7, 6)
  V_h                    cuatro marcas genéricas, h = 3, 4
  R_h_a_b                caso F con hasta 11 altos y la regla de alternancia; las b primeras marcas (tres, si a = 6),
                         antes que todos los altos
  Dc11_12, Dt11_12, Dc12_11, Dt12_11   once puntos de paso de un color y doce del otro (familia D)
  AB19_10                bloques
Pasos: compila los generadores (`../genM`, `../genF`), sus exportadores y una biblioteca nativa; por fórmula,
CNF escrito por el exportador, CaDiCaL --lrat, recorte y módulo de Lean con su certificado (SALIDA/lcert.jsonl);
después `ES7/`, Kept69All y Final69N, con auditoría y leanchecker. Si una fórmula sale satisfacible lo dice,
guarda la solución en SALIDA/X.modelo y no empieza ninguna más. --hasta deja sin hacer las que tardaron más en
la búsqueda (tiempos orientativos en `SEG`). Un certificado de más de 600 MB se parte en trozos de 500 MB,
cada uno en su módulo, como en `../leanK/final70.py`. Nada de esto es de confianza salvo Lean.
"""
import argparse, hashlib, json, os, shutil, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

AQUI = Path(__file__).resolve().parent
GENM = AQUI.parent / "genM"
GENF = AQUI.parent / "genF"
GENG = AQUI.parent / "genG"
LEANK = AQUI.parent / "leanK"
LEANG = AQUI.parent / "leanG"
MODULOS = ["TerminalSame22", "Split45", "Regla", "Kept44", "Reflect45", "Main45", "SelF", "SelFPoints", "SelFRead",
           "SelFFirst", "SelFRealise", "SelFMake", "SelR", "PassXY", "Refs69", "Final69"]
HEREDADOS = ["S20_0", "Y0_12", *(f"M23_{h}" for h in range(3, 12))]
assert len(HEREDADOS) == 11
CASOS_F = [(h, a) for a in range(1, 7) for h in range(3, 12) if h <= 2 * a + 1 and (a <= 3 or a + 2 <= h)]
FORMULAS = ([("AB", 19, 10)] + [("V", 0, h) for h in (3, 4)] + [("S", 23, h) for h in range(3, 12)] +
            [("K", h, m) for m in (4, 5, 6) for h in range(3, m + 2)] +
            [("F", h, a) for h, a in sorted(CASOS_F)] + [(t, x, y) for x, y in ((11, 12), (12, 11)) for t in ("Dc", "Dt")])
assert len(FORMULAS) == 50
# Segundos de la búsqueda sin certificado (orientativos; equipos distintos). Las que no están son largas.
SEG = {"AB19_10": 35, "Dc11_12": 1212, "Dt11_12": 562, "Dc12_11": 1607, "Dt12_11": 562, "V_3": 3, "V_4": 52, "KR_3_4": 2, "KR_4_4": 19, "KR_5_4": 211, "KR_3_5": 5, "KR_4_5": 20, "KR_5_5": 203,
       "KR_6_5": 1683, "KR_3_6": 5, "KR_4_6": 12, "KR_5_6": 153, "KR_6_6": 1016, "KR_7_6": 6514,        **{f"S23_{h}": 192 for h in range(3, 12)},
       **{f"R_{h}_{a}_{max(h - 1 - a, 1)}": {3: 2, 4: 35, 5: 200 if a == 3 else 100}[h] for h, a in CASOS_F if h <= 5}}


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
    return {"V": f"V_{h}", "K": f"KR_{s}_{h}", "F": f"R_{s}_{h}_{max(s - 1 - h, 1)}"}.get(t, f"{t}{s}_{h}")


def expresion(t, s, h):
    """Módulo de Lean, término y argumentos del exportador (exportf para GenF y GenR, exportm para GenM y GenD)."""
    if t in ("Dc", "Dt"):
        return "GenD", f"GenD.blocks ⟨{s}, {h}, {'true' if t == 'Dc' else 'false'}⟩", [t, s, h]
    if t in "SM":
        return "GenM", f"GenM.blocks ⟨.{t}, {s}, {h}⟩", [t, s, h]
    ps = max(s - 1 - h, 1)
    q, vm, post, c2, op, n, cola, an = {"V": (0, 4, 0, 0, "-", 23, 4, 0), "K": (h, 0, 0, 0, "r", 23, 4, 0),
        "F": (h, 0, ps, 4, "mpr", 23, 4, max(ps, 3) if h == 6 else ps), "AB": (0, 0, 0, 0, "n", s, h, 0)}[t]
    x = {"V": h, "AB": 0}.get(t, s); b = lambda k: "true" if k in op else "false"
    g = "GenR" if "r" in op else "GenF"
    return g, (f"{g}.blocks ⟨{x}, {q}, {vm}, {post}, {c2}, {b('m')}, {b('p')}, {b('l')}, {n}, {cola}, {b('n')}, {an}⟩"), \
        [x, q, vm, post, c2, op, n, cola, an]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("proyecto", type=Path)
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--salida", type=Path)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--lean-jobs", type=int, default=2)
    ap.add_argument("--solo", nargs="*", help="solo estas fórmulas, sin montar el final")
    ap.add_argument("--hasta", type=float, help="solo las que tardaron como mucho estos segundos, sin montar el final")
    ap.add_argument("--borrar-cert", action="store_true", help="borrar cada .cert ya incluido en su .olean")
    ap.add_argument("--repetir", action="store_true", help="repetir al final todas las evaluaciones nativas")
    ap.add_argument("--sin-final", action="store_true", help="solo los certificados y sus módulos")
    ap.add_argument("--sin-lean", action="store_true", help="solo los certificados, sin ningún módulo de Lean")
    ap.add_argument("--trozo", type=int, default=5 * 10**8, help="bytes de cada trozo de un certificado grande")
    a = ap.parse_args()
    P = a.proyecto.resolve()
    C = (a.salida or P.parent / "certs69").resolve()
    lib = P / ".lake/build/lib/lean"; tmp = C / "lean"
    for d in (tmp / "LCert", lib / "LCert", lib / "ES7"):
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

    need = [lib / "ES7/AllG.olean", lib / "All151.olean", lib / "ES7/TerminalN.olean",
            *(lib / "ES7" / f"{m}.olean" for m in ("TerminalSame", "PassD", "PassBound", "Equality", "SelMake")),
            *(lib / "KCert" / f"{m}.olean" for m in HEREDADOS)]
    if not a.solo and not a.hasta and not a.sin_final and not a.sin_lean and not all(x.exists() for x in need):
        raise SystemExit("Faltan módulos previos de 69: " + ", ".join(str(x) for x in need if not x.exists()))
    env = json.loads(subprocess.run(["lake", "env", sys.executable, "-c",
          "import os,json;print(json.dumps({k:os.environ[k] for k in ('LEAN_PATH','PATH') if k in os.environ}))"],
          cwd=P, capture_output=True, text=True, check=True).stdout.strip().splitlines()[-1])
    pre = Path(subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=P, capture_output=True,
                              text=True, check=True).stdout.strip())

    # 1. Generadores, exportador y biblioteca nativa
    # Sym, SymL, GenM y GenA no se recompilan si ya están: los módulos KCert dependen de ellos.
    for g, m in ((GENM, "Sym"), (GENM, "SymL"), (GENM, "GenM"), (GENM, "GenA"), (GENM, "GenD"), (GENM, "ExportM"), (GENF, "GenF"), (GENF, "GenR"), (GENF, "ExportF")):
        o = lib / f"{m}.olean" if m in ("GenF", "GenR", "ExportF") or not (lib / f"{m}.olean").exists() else tmp / f"{m}.olean"
        corre("lake", "env", "lean", f"--root={g}", "-o", o, "-c", tmp / f"{m}.c", g / f"{m}.lean")
        if o.parent == tmp and huella(o) != huella(lib / f"{m}.olean"):
            raise SystemExit(f"{m}.olean del proyecto no corresponde a {g}/{m}.lean: relanzar antes final70.py")
    enlaza(tmp / "exportm", pre / "bin/leanc", "-O2", *(tmp / f"{m}.c" for m in ("Sym", "GenM", "GenA", "GenD", "ExportM")))
    enlaza(tmp / "exportf", pre / "bin/leanc", "-O2", *(tmp / f"{m}.c" for m in ("Sym", "GenF", "GenR", "ExportF")))
    so = tmp / ("libL.dylib" if sys.platform == "darwin" else "libL.so")
    r = subprocess.run([str(pre / "bin/leanc"), "-O3", "-fPIC", "-DLEAN_EXPORTING", "-shared", "-o", f"{so}.nuevo",
                        *(str(tmp / f"{m}.c") for m in ("Sym", "SymL", "GenM", "GenF", "GenR", "GenD"))], capture_output=True, text=True)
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
        *(huella(lib / f"{m}.olean") for m in ("Sym", "GenM", "GenF"))]).encode()).hexdigest()
    base_d = hashlib.sha256((base + huella(lib / "GenD.olean")).encode()).hexdigest()
    base_r = hashlib.sha256((base + huella(lib / "GenR.olean")).encode()).hexdigest()
    con_trozos = lambda b: hashlib.sha256((b + huella(lib / "SymL.olean")).encode()).hexdigest()
    log = C / "lcert.jsonl"; cerrojo = threading.Condition(); fallo = threading.Event()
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
        t, s, h = f; n = nombre(*f); dest = lib / "LCert" / f"{n}.olean"
        F, Pr, Ce, body, Mo = (C / f"{n}.{x}" for x in ("cnf", "lrat", "cert", "body", "modelo"))
        imp, expr, args = expresion(t, s, h)
        clave = {"GenD": base_d, "GenR": base_r}.get(imp, base)
        exportador = "exportf" if imp in ("GenF", "GenR") else "exportm"

        def fuente_de(k):
            """El módulo de la fórmula, con el certificado entero (k = 0) o en k trozos ya compilados."""
            if not k:
                return f"""import {imp}
namespace LCert
def c{n} : String := include_str {json.dumps(str(Ce))}
theorem {n} : Sym.Unsat ({expr}) :=
  Sym.check_sound (cert := c{n}) (by native_decide)
end LCert
#print axioms LCert.{n}
"""
            return f"import {imp}\nimport SymL\n" + "".join(f"import LCert.{n}_p{i}\n" for i in range(k)) + f"""
namespace LCert
theorem {n} : Sym.Unsat ({expr}) :=
  Sym.checkL_sound (certs := [{", ".join(f"c{n}_p{i}" for i in range(k))}]) (by native_decide)
end LCert
#print axioms LCert.{n}
"""

        v = hechos.get(n); k = len(v.get("trozos", [])) if v else 0
        if v and v.get("base") == (con_trozos(clave) if k else clave) and dest.exists() and \
                v.get("fuente_sha256") == hashlib.sha256(fuente_de(k).encode()).hexdigest() and \
                huella(dest) == v.get("olean_sha256") and (not Ce.exists() or huella(Ce) == v["cert_sha256"]) and \
                all(d.exists() and huella(d) == x for d, x in
                    ((lib / "LCert" / f"{n}_p{i}.olean", x) for i, x in enumerate(v.get("trozos", [])))):
            return True
        if fallo.is_set():
            return False
        reg = dict(caso=n, cadical=ver, ok=False)
        try:
            if not Ce.exists():
                pide = 10**9 if SEG.get(n, 9999) <= 700 else 6 * 10**9
                with cerrojo:
                    while reservado[0] and shutil.disk_usage(C)[2] - reservado[0] - pide < 3 * 10**9:
                        cerrojo.wait(30)
                    reservado[0] += pide
                try:
                    nv, nc = subprocess.run([str(tmp / exportador), *map(str, args), str(body)], capture_output=True,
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
                src = tmp / "LCert" / f"{m}.lean"
                src.write_text(texto)
                abre_lean(pide)
                try:
                    r = subprocess.run([str(pre / "bin/lean"), *nativa, f"--root={tmp}", "-o", str(lib / "LCert" / f"{m}.olean"),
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
                    ok, salida = compila(f"{n}_p{i}", f"namespace LCert\ndef c{n}_p{i} : String := include_str {json.dumps(str(T))}\nend LCert\n",
                                         10**9 + 7 * T.stat().st_size // 2)
                    if not ok:
                        raise RuntimeError(f"trozo {i}: {salida[:200]}")
                    T.unlink(); reg["trozos"].append(huella(lib / "LCert" / f"{n}_p{i}.olean"))
                pide = min(pide, 5 * 10**9)
            texto = fuente_de(k)
            ok, salida = compila(n, texto, pide)
            reg.update(ok=ok, lean_s=round(time.time() - t1, 1), olean_B=dest.stat().st_size if dest.exists() else None,
                       olean_sha256=huella(dest) if dest.exists() else None, fuente_sha256=hashlib.sha256(texto.encode()).hexdigest(),
                       base=con_trozos(clave) if k else clave, salida=salida)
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

    lista = [f for f in FORMULAS if (not a.solo or nombre(*f) in a.solo) and (not a.hasta or SEG.get(nombre(*f), 1e9) <= a.hasta)]
    lista.sort(key=lambda f: SEG.get(nombre(*f), 1e9), reverse=not a.hasta)  # las largas primero, salvo con --hasta
    with ThreadPoolExecutor(a.jobs) as ex:
        v = list(ex.map(una, lista))
    print(f"{'CERTIFICADOS' if a.sin_lean else 'FÓRMULAS EN LEAN'}: {sum(v)} de {len(lista)}", flush=True)
    if not all(v):
        raise SystemExit("Falta alguna fórmula o alguna ha fallado")
    if a.solo or a.hasta or a.sin_final or a.sin_lean:
        return

    # 3. Enlace geométrico y teorema final
    for m in MODULOS:
        corre("lake", "env", "lean", f"--root={AQUI}", "-o", lib / "ES7" / f"{m}.olean", AQUI / "ES7" / f"{m}.lean")
    corre("lake", "env", "lean", f"--root={LEANG}", "-o", tmp / "AuditG.olean", LEANG / "ES7/AuditG.lean")
    shutil.copyfile(tmp / "AuditG.olean", lib / "ES7/AuditG.olean.nuevo")
    os.replace(lib / "ES7/AuditG.olean.nuevo", lib / "ES7/AuditG.olean")
    for m in ("Kept69All", "Final69N"):
        corre("lake", "env", "lean", f"--root={AQUI}", "-o", lib / f"{m}.olean", AQUI / f"{m}.lean")
    print("COTA 69, VERSIÓN LIGERA: COMPILADA (213 evaluaciones nativas)", flush=True)
    trozos = [f"LCert.{r['caso']}_p{i}" for r in {r["caso"]: r for r in map(json.loads, open(log)) if r.get("ok")}.values()
              for i in range(len(r.get("trozos", [])))]
    for m in ["Sym", "SymL", "GenM", "GenA", "GenD", "GenF", "GenR"] + [f"ES7.{m}" for m in MODULOS] + trozos + \
             [f"LCert.{nombre(*f)}" for f in FORMULAS] + [f"KCert.{m}" for m in HEREDADOS] + ["Kept69All", "All151", "GCert.T24", "ES7.TerminalN", "Final69N"]:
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
        (tmp / "Repetir69.lean").write_text("import Final69N\n#native_recheck ES7.erdos_szekeres_seven_69N\n")
        corre("lake", "env", "lean", *nativa, tmp / "Repetir69.lean")


if __name__ == "__main__":
    main()
