#!/usr/bin/env python3
"""Genera los certificados que lee Lean (GenG.checkS) para las 151 fórmulas G(k, h) necesarias.

  python3 hacer_certificados.py --cadical RUTA --empaquetar RUTA --salida CARPETA [--jobs 6] [--solo G1_2 ...]

Por caso: escribe la fórmula, CaDiCaL da la prueba LRAT, `empaquetar_lrat` la recorta y la deja en
CARPETA/Gk_h.cert, y se borran fórmula y prueba. Anota en certificados.jsonl. Se puede interrumpir
y relanzar. Nada de esto es de confianza: quien comprueba es Lean.
"""
import argparse, hashlib, json, os, shutil, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
AQUI = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [AQUI, os.path.dirname(AQUI)]
import uno_r24
TODOS = [(k, h) for k in range(19) for h in uno_r24.rango_h(k)]
assert len(TODOS) == 151


def main():
    ap = argparse.ArgumentParser()
    for x in ("cadical", "empaquetar", "salida"):
        ap.add_argument("--" + x, required=True)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--previos", help="registro con solver_s y prueba_B de otra pasada, para ordenar")
    ap.add_argument("--solo", nargs="*")
    a = ap.parse_args()
    assert uno_r24.autocontrol()
    os.makedirs(a.salida, exist_ok=True)
    log = os.path.join(a.salida, "certificados.jsonl")
    hechos = set()
    if os.path.exists(log):
        for r in map(json.loads, open(log)):
            f = os.path.join(a.salida, r["caso"] + ".cert")
            if r.get("ok") and os.path.exists(f) and os.path.getsize(f) == r["cert_B"]:
                hechos.add(r["caso"])
    prev = {r["caso"]: r for r in map(json.loads, open(a.previos))} if a.previos else {}
    casos = [c for c in TODOS if "G%d_%d" % c not in hechos and (not a.solo or "G%d_%d" % c in a.solo)]
    casos.sort(key=lambda c: -prev.get("G%d_%d" % c, {}).get("solver_s", 0))
    ver = subprocess.run([a.cadical, "--version"], capture_output=True, text=True).stdout.strip()
    cerrojo = threading.Condition(); reservado = [0, 0]  # bytes reservados, casos en marcha

    def uno(c):
        n = "G%d_%d" % c; base = os.path.join(a.salida, n)
        F, P, C = base + ".cnf", base + ".lrat", base + ".tmp"
        pide = int(1.3 * prev.get(n, {}).get("prueba_B", 10**9)) + 2 * 10**8
        with cerrojo:
            while reservado[1] and shutil.disk_usage(a.salida)[2] - reservado[0] - pide < 2 * 10**9:
                cerrojo.wait(20)
            reservado[0] += pide; reservado[1] += 1
        reg = dict(caso=n, cadical=ver, ok=False)
        try:
            nv, nc, sha = uno_r24.escribir(*c, F)
            reg.update(variables=nv, clausulas=nc, sha256=sha)
            t = time.time()
            s = subprocess.run([a.cadical, "-q", "-n", "--lrat", F, P], capture_output=True, text=True)
            reg.update(codigo=s.returncode, solver_s=round(time.time() - t, 1))
            if s.returncode == 20:
                reg["prueba_B"] = os.path.getsize(P)
                e = subprocess.run([a.empaquetar, str(nc), P, C], capture_output=True, text=True)
                reg["empaquetar"] = (e.stdout + e.stderr).strip()[:200]
                if e.returncode == 0:
                    h = hashlib.sha256()
                    with open(C, "rb") as fh:
                        for b in iter(lambda: fh.read(1 << 22), b""):
                            h.update(b)
                    reg.update(cert_B=os.path.getsize(C), cert_sha256=h.hexdigest(), ok=True)
                    os.replace(C, base + ".cert")
        except Exception as x:
            reg["error"] = repr(x)[:200]
        finally:
            for f in (F, P, C):
                if os.path.exists(f):
                    os.remove(f)
            with cerrojo:
                reservado[0] -= pide; reservado[1] -= 1; cerrojo.notify_all()
        reg["fecha"] = time.strftime("%Y-%m-%d %H:%M:%S")
        with cerrojo, open(log, "a") as fh:
            fh.write(json.dumps(reg) + "\n")
        print(json.dumps(reg), flush=True)
        return reg["ok"]

    with ThreadPoolExecutor(a.jobs) as ex:
        v = list(ex.map(uno, casos))
    print("RESUMEN: nuevos", sum(v), "de", len(v), "| ya hechos", len(hechos), flush=True)
    sys.exit(0 if all(v) else 1)


if __name__ == "__main__":
    main()
