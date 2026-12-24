#!/usr/bin/env python3
"""Certifica la familia G(k, h), 0 <= k <= 18: CaDiCaL escribe la prueba LRAT, `recortar_lrat`
la reduce (no es de confianza) y `cake_lpr` (verificado en CakeML) comprueba la prueba recortada
contra la fórmula completa. Solo cuenta la línea «s VERIFIED UNSAT».

  python3 certificar_uno.py --cadical RUTA --cake RUTA --recortar RUTA --jobs 6 [--al-reves] [--solo G1_2 ...]

Anota en cert_uno.jsonl y borra fórmula y pruebas al acabar cada caso. Se puede interrumpir y
relanzar: no repite los casos ya certificados. G0_h es la fórmula F23_h de Uyar.
"""
import argparse, hashlib, json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
AQUI = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, AQUI)
import uno_r24
TODOS = [(k, h) for k in range(19) for h in uno_r24.rango_h(k)]
assert len(TODOS) == 151


def main():
    ap = argparse.ArgumentParser()
    for x in ("cadical", "cake", "recortar"):
        ap.add_argument("--" + x, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--timeout", type=int, default=28800)
    ap.add_argument("--heap", type=int, default=4000, help="MB de montón para cake_lpr")
    ap.add_argument("--al-reves", action="store_true", help="empezar por h grande")
    ap.add_argument("--solo", nargs="*")
    ap.add_argument("--carpeta", default=os.path.join(AQUI, "cert_uno"))
    a = ap.parse_args()
    assert uno_r24.autocontrol()
    os.makedirs(a.carpeta, exist_ok=True)
    log = os.path.join(AQUI, "cert_uno.jsonl")
    hechos = {r["caso"] for r in map(json.loads, open(log)) if r["verificado"]} if os.path.exists(log) else set()
    casos = [c for c in TODOS if f"G{c[0]}_{c[1]}" not in hechos and (not a.solo or f"G{c[0]}_{c[1]}" in a.solo)]
    casos.sort(key=lambda c: (-c[1] if a.al_reves else c[1], c[0]))
    ver = subprocess.run([a.cadical, "--version"], capture_output=True, text=True).stdout.strip()

    def uno(c):
        n = f"G{c[0]}_{c[1]}"; F = os.path.join(a.carpeta, n + ".cnf"); P = F[:-4] + ".lrat"; R = F[:-4] + ".rec"
        nv, nc, sha = uno_r24.escribir(*c, F)
        reg = dict(caso=n, variables=nv, clausulas=nc, sha256=sha, cadical=ver, verificado=False)
        try:
            t = time.time(); s = subprocess.run([a.cadical, "-q", "-n", "-t", str(a.timeout), "--lrat", F, P], capture_output=True, text=True)
            reg.update(codigo=s.returncode, solver_s=round(time.time()-t, 1))
            if s.returncode == 20:
                reg["prueba_B"] = os.path.getsize(P)
                r = subprocess.run([a.recortar, str(nc), P, R], capture_output=True, text=True)
                usar = R if r.returncode == 0 else P
                reg.update(recortada_B=os.path.getsize(usar) if usar == R else None)
                t = time.time()
                k = subprocess.run([a.cake, f"--CML_HEAP_SIZE={a.heap}", "--CML_STACK_SIZE=1000", F, usar], capture_output=True, text=True)
                reg.update(cake=k.stdout.strip()[:200] or k.stderr.strip()[:200], cake_s=round(time.time()-t, 1),
                           verificado=k.stdout.strip() == "s VERIFIED UNSAT")
        except Exception as x:
            reg["error"] = repr(x)[:200]
        for f in (F, P, R):
            if os.path.exists(f) and reg.get("codigo") != 10:
                os.remove(f)
        reg["fecha"] = time.strftime("%Y-%m-%d %H:%M:%S")
        with open(log, "a") as fh:
            fh.write(json.dumps(reg) + "\n")
        print(json.dumps(reg), flush=True)
        return reg["verificado"]

    with ThreadPoolExecutor(a.jobs) as ex:
        v = list(ex.map(uno, casos))
    print("RESUMEN: verificados", sum(v), "de", len(v))


if __name__ == "__main__":
    main()
