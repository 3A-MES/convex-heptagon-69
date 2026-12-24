#!/usr/bin/env python3
"""Lista prevista de las 213 evaluaciones nativas de ES7.erdos_szekeres_seven_69N, y cotejo con la que da Lean.

  python3 manifiesto_69.py > manifiesto_69.tsv                                 la lista prevista
  python3 manifiesto_69.py --lista ARCHIVO [--equipo EQUIPO] [--teorema 71N]   cotejo con una salida de #native_list

#native_audit exige el total (213), la forma de cada evaluación y que no haya otros axiomas, pero no deja escrito
qué fórmula comprueba cada una. Esa lista la da #native_list, que ya existe (../leanG/ES7/AuditG.lean). Se obtiene en
un equipo que tenga Final69N compilado, sin cambiar ningún guion ni fuente y sin repetir ningún cálculo, desde la
carpeta del proyecto de Lean donde lo compiló final69.py:

  printf 'import Final69N\\n#native_list ES7.erdos_szekeres_seven_69N\\n' > Lista69.lean
  lake env lean Lista69.lean > formulas_69N_EQUIPO.txt

La lista prevista no sale de la demostración, sino del reparto de casos:

- 151 de GenG.checkS: G(k, h) con 0 <= k <= 18 y max(1, 3 - k) <= h <= min(11, 19 - k) (rechazados);
- 1 de NativeRUP.check: T24 (cota terminal);
- 61 de Sym.check o Sym.checkL (retenidos): las 11 heredadas de 70 (KCert) y las 50 nuevas (LCert), con el término
  de Lean que escriben final70.py y final69.py en el enunciado de cada módulo. Cuál de los dos comprobadores lleva
  cada una depende del equipo: Sym.checkL si su certificado se compiló en trozos.

Cómo se leen los 61 términos de los retenidos. Los guiones los escriben con todos los parámetros, por posición
(GenR.blocks ⟨3, 4, 0, 0, 0, false, false, false, 23, 4, false, 0⟩), y Lean los imprime con el nombre de cada campo y
sin los que tienen su valor por defecto (GenR.blocks { h := 3, q := 4 }). Aquí las dos formas se llevan a la misma:
el generador y el valor de todos los campos de su estructura Par, en su orden. Los nombres, los tipos y los valores
por defecto se leen de las fuentes de Lean (../genM/GenM.lean, GenA.lean y GenD.lean, y ../genF/GenF.lean, que es
también la de GenR), no se copian aquí. Un campo que no existe, repetido, con un valor que no es de su tipo, o que
falta sin tener valor por defecto, hace que la línea no se deje leer, y eso es un fallo: nunca se da por buena.

El cotejo compara, como multiconjuntos, comprobador y fórmula. Sin --equipo, de los retenidos solo se mira que el
comprobador sea Sym.check o Sym.checkL. Con --equipo se exige además el de cada fórmula según los registros de ese
equipo (lcert_EQUIPO_69.jsonl y el de su fase de 70): Sym.checkL en las que tienen el certificado en trozos y
Sym.check en las demás. Si el registro de la fase de 70 no tiene alguna heredada, de esa no se exige y se dice.

Probado con las listas reales: la de 71 (../leanG/formulas_71N.txt, del Air, 152 líneas) y la de 69 del MacBook Pro
(formulas_69N_pro.txt, 213 líneas).
"""
import collections, importlib.util, json, os, re, sys

A = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True


def carga(nombre, ruta):
    s = importlib.util.spec_from_file_location(nombre, ruta)
    m = importlib.util.module_from_spec(s); s.loader.exec_module(m)   # solo sus listas; no ejecuta nada
    return m


F69 = carga("final69", os.path.join(A, "final69.py"))
F70 = carga("final70", os.path.join(A, "..", "leanK", "final70.py"))
G = [(k, h) for k in range(19) for h in range(max(1, 3 - k), min(11, 19 - k) + 1)]
HEREDADAS = [("S", 20, 0), ("Y", 0, 12)] + [("M", 23, h) for h in range(3, 12)]
assert len(G) == 151 and [F70.nombre(*f) for f in HEREDADAS] == F69.HEREDADOS and len(F69.FORMULAS) == 50


def campos(ruta):
    """Los campos de `structure Par` de un generador, en su orden: (nombre, tipo, valor por defecto o None)."""
    t = open(os.path.join(A, ruta), encoding="utf-8").read()
    m = re.search(r"^structure Par where\n((?:  .*\n)*?)  deriving ", t, re.M)
    assert m, ruta
    cs = []
    for l in m.group(1).splitlines():
        x = re.fullmatch(r"(\w+) : (Nat|Bool|Task)(?: := (\w+))?", l.split("--")[0].strip())
        assert x, (ruta, l)
        cs.append(x.groups())
    return cs


PAR = {"GenM": campos("../genM/GenM.lean"), "GenA": campos("../genM/GenA.lean"), "GenD": campos("../genM/GenD.lean"),
       "GenF": campos("../genF/GenF.lean")}
PAR["GenR"] = PAR["GenF"]      # GenR.blocks toma el Par de GenF (GenR.lean: `open Sym GenF`)


def valor(tipo, texto):
    """Un valor de Lean, leído según el tipo de su campo; None si no es de ese tipo."""
    if tipo == "Nat":
        return int(texto) if re.fullmatch(r"0|[1-9]\d*", texto) else None
    if tipo == "Bool":
        return {"true": True, "false": False}.get(texto)
    x = re.fullmatch(r"(?:GenM\.Task|Task)?\.([MSLC])", texto)      # .M, Task.M o GenM.Task.M
    return x.group(1) if x else None


def termino(texto):
    """(generador, valores de todos los campos de su Par, en su orden) de un término escrito por posición,
    `GenX.blocks ⟨…⟩`, o por nombre, `GenX.blocks { campo := valor, … }`; en la segunda forma, los campos que no
    aparecen toman su valor por defecto. None si el texto no se deja leer así."""
    m = re.fullmatch(r"(Gen[MADFR])\.blocks (?:⟨(.*)⟩|\{(.*)\})", texto.strip())
    if not m:
        return None
    g, pos, nom = m.groups()
    cs = PAR[g]
    if pos is not None:
        vs = [x.strip() for x in pos.split(",")]
        if len(vs) != len(cs):
            return None
        vals = [valor(t, v) for (_, t, _), v in zip(cs, vs)]
    else:
        dados = {}
        for x in (nom.split(",") if nom.strip() else []):
            y = re.fullmatch(r"\s*(\w+) := (\S+)\s*", x)
            if not y or y.group(1) in dados:
                return None
            dados[y.group(1)] = y.group(2)
        if set(dados) - {c for c, _, _ in cs}:
            return None
        vals = [valor(t, dados[c]) if c in dados else (None if d is None else valor(t, d)) for c, t, d in cs]
    return None if None in vals else (g, tuple(vals))


def escribe(f):
    """Un término leído, por posición y con todos sus campos, como lo escriben final69.py y final70.py."""
    v = lambda x: ("true" if x else "false") if isinstance(x, bool) else ("." + x if isinstance(x, str) else str(x))
    return "%s.blocks ⟨%s⟩" % (f[0], ", ".join(map(v, f[1])))


def previsto(teorema="69N"):
    """Filas (comprobador, módulo, fórmula, dónde se usa)."""
    filas = [("GenG.checkS", f"GCert.G{k}_{h}", f"{k} {h}", "unsat151") for k, h in G]
    filas.append(("NativeRUP.check", "GCert.T24", "ES7.T24.rows", "terminal_bound_native"))
    if teorema == "69N":
        uso = lambda n: "same23Unsat" if n.startswith("S23_") or n == "Y0_12" else "formulas69"
        filas += [("Sym", "KCert." + F70.nombre(*f), F70.expresion(*f)[1], uso(F70.nombre(*f))) for f in HEREDADAS]
        filas += [("Sym", "LCert." + F69.nombre(*f), F69.expresion(*f)[1], uso(F69.nombre(*f))) for f in F69.FORMULAS]
    return filas


def en_trozos(equipo, abre=open):
    """De los registros de un equipo: módulo → True si su certificado se compiló en trozos (Sym.checkL), False si
    entró entero (Sym.check). De cada fórmula vale la última línea con ok. Las heredadas que no estén en el
    registro de la fase de 70 no aparecen."""
    r = {}
    rutas = [(os.path.join(A, f"lcert_{equipo}_69.jsonl"), "LCert.", {F69.nombre(*f) for f in F69.FORMULAS})]
    for p in (os.path.join(A, "..", "leanK", f"kcert_{equipo}.jsonl"), os.path.join(A, "..", "leanK", f"kcert_{equipo}_70.jsonl"),
              os.path.join(A, f"kcert_{equipo}_70.jsonl")):
        if os.path.exists(p):
            rutas.append((p, "KCert.", set(F69.HEREDADOS)))
            break
    for p, pre, casos in rutas:
        for d in (json.loads(l) for l in abre(p, encoding="utf-8") if l.strip()):
            if d.get("ok") and d["caso"] in casos:
                r[pre + d["caso"]] = bool(d.get("trozos"))
    return r


def coteja(lineas, teorema="69N", equipo=None, nombre="", abre=open):
    """Compara las líneas de una salida de #native_list con la lista prevista. Escribe el informe y devuelve 0 o 1."""
    filas = previsto(teorema)
    SYM = ("Sym.check", "Sym.checkL")
    quiere, modulo = collections.Counter(), {}
    for c, m, f, _ in filas:
        k = (c, termino(f)) if c == "Sym" else (c, f)
        assert k[1] is not None, f
        quiere[k] += 1; modulo[k] = m
    assert sum(quiere.values()) == len(quiere) == len(filas)      # las previstas son todas distintas
    lineas = [l.strip() for l in lineas if l.strip()]
    hay, exactos, raras, lleva = collections.Counter(), collections.Counter(), [], collections.defaultdict(list)
    for l in lineas:
        c, _, resto = l.partition(" ")
        exactos[c] += 1
        if c in SYM and termino(resto):
            hay[("Sym", termino(resto))] += 1; lleva[("Sym", termino(resto))].append(c)
        elif c == "GenG.checkS" and re.fullmatch(r"(0|[1-9]\d*) (0|[1-9]\d*)", resto):
            hay[(c, resto)] += 1
        elif c == "NativeRUP.check" and re.fullmatch(r"[\w.]+", resto):
            hay[(c, resto)] += 1
        else:
            raras.append(l)
    fallos = []

    def pide(c, m):
        print(("  bien   " if c else "  FALLO  ") + m)
        if not c: fallos.append(m)

    ver = lambda k: escribe(k[1]) if k[0] == "Sym" else k[1]
    print(f"Lista de Lean: {nombre} ({len(lineas)} líneas). Teorema: ES7.erdos_szekeres_seven_{teorema}")
    pide(len(lineas) == len(filas), "%d evaluaciones, las previstas" % len(filas))
    pide(not raras, "todas las líneas llevan un comprobador admitido y una fórmula legible")
    for l in raras[:5]:
        print("         no se deja leer: " + l[:160])
    for c, que in (("GenG.checkS", "las 151 de GenG.checkS son G(k, h) con 0 <= k <= 18 y max(1, 3 - k) <= h <= min(11, 19 - k), una vez cada una"),
                   ("NativeRUP.check", "la de NativeRUP.check es T24, una vez"),
                   ("Sym", "las 61 de Sym.check y Sym.checkL son las 11 heredadas y las 50 nuevas, por generador y por el valor de todos sus parámetros, una vez cada una")):
        q = collections.Counter({k: v for k, v in quiere.items() if k[0] == c})
        h = collections.Counter({k: v for k, v in hay.items() if k[0] == c})
        if not q and not h:
            continue
        pide(q == h, que)
        for etiqueta, d in (("faltan", q - h), ("sobran", h - q)):
            if d:
                print("         %s %d: %s" % (etiqueta, sum(d.values()), "; ".join(ver(k) for k in sorted(d, key=str)[:6])))
    print("  nota   por comprobador: " + ", ".join("%d de %s" % (n, c) for c, n in sorted(exactos.items())))
    if teorema == "69N" and equipo:
        tr = en_trozos(equipo, abre)
        sym = [k for k in quiere if k[0] == "Sym"]
        mal = sorted(modulo[k] for k in sym if modulo[k] in tr and lleva.get(k) != [SYM[tr[modulo[k]]]])
        nT = sum(1 for k in sym if tr.get(modulo[k]))
        pide(not mal, "cada una lleva el comprobador que le toca por los registros de %s: Sym.checkL las %d que tienen el certificado en trozos y Sym.check las otras %d"
             % (equipo, nT, sum(1 for k in sym if modulo[k] in tr) - nT))
        if mal:
            print("         con otro comprobador, o sin línea propia: " + ", ".join(mal))
        sin = sorted(modulo[k] for k in sym if modulo[k] not in tr)
        if sin:
            print("  nota   sin línea en los registros de %s, y por eso sin comprobador exigido: %s" % (equipo, ", ".join(sin)))
    elif teorema == "69N":
        print("  nota   sin --equipo no se exige cuál de los dos comprobadores, Sym.check o Sym.checkL, lleva cada fórmula de los retenidos")
    print()
    print("LA LISTA DE LEAN ES LA PREVISTA" if not fallos else "FALLOS: %d\n- " % len(fallos) + "\n- ".join(fallos))
    return 1 if fallos else 0


if __name__ == "__main__":
    arg = sys.argv[1:]
    teorema = arg[arg.index("--teorema") + 1] if "--teorema" in arg else "69N"
    assert teorema in ("69N", "71N")
    if "--lista" in arg:
        archivo = arg[arg.index("--lista") + 1]
        equipo = arg[arg.index("--equipo") + 1] if "--equipo" in arg else None
        sys.exit(coteja(open(archivo, encoding="utf-8").read().split("\n"), teorema, equipo, archivo))
    print("n\tcomprobador\tmódulo\tfórmula (término de Lean)\tse usa en")
    for i, (c, m, f, u) in enumerate(previsto(teorema), 1):
        print(f"{i}\t{'Sym.check o Sym.checkL' if c == 'Sym' else c}\t{m}\t{f}\t{u}")
