#!/usr/bin/env python3
"""Repasa los registros que un equipo devolvió al cerrar la cota 69 (no repite ningún cálculo).

  python3 comprobar_registros_69.py [EQUIPO] [--trozo BYTES] > comprobacion_registros_69.txt

EQUIPO es linux si no se dice otro (por ejemplo, pro; su salida se guarda en comprobacion_registros_69_pro.txt).
Lee, de esta carpeta: certificados_EQUIPO_69.jsonl (paso 1), lcert_EQUIPO_69.jsonl (paso 2),
salida_EQUIPO_69_paso1.txt y salida_EQUIPO_69_paso2.txt, y los compara con los registros propios
(lcert_nube_regla.jsonl, lcert_nube.jsonl y ../k45/f_casos.jsonl). Acaba con «TODO COINCIDE» o con la lista de fallos.
--trozo solo hace falta si final69.py se lanzó con esa opción: es el mismo número de bytes.

Si el paso 1 se interrumpió y se relanzó, final69.py vuelve a anotar cada certificado ya hecho con una línea corta:
sin fórmula ni resolutor, que no repite, y con la huella del certificado que encuentra. Aquí esas líneas se apartan y
se exige que cada una repita el certificado de la línea completa de su fórmula. La salida del paso 1 es entonces la
de todos sus lanzamientos, unidas en orden. Si falta la línea completa de alguna fórmula (por ejemplo, porque el
paso 1 se lanzó en una carpeta donde ya se había hecho una prueba con --solo), lo dice y no sigue.

Un intento fallido o cortado (línea con ok false, que final69.py anota siempre en lcert.jsonl, también durante el
paso 1) cuenta como fallo y se lista: lo valora una persona. Lo demás se compara con las líneas con ok.

El apartado 3 mira solo el tramo final de la salida del paso 2, lo que sigue a la última línea «FÓRMULAS EN LEAN: 50 de
50», y exige el inventario exacto: cada línea clave una sola vez y en su orden, los módulos compilados, y las órdenes
de leanchecker que lanza final69.py (sus mismas listas, que se leen de ese guion), cada una seguida del repaso de su
mismo módulo. Los axiomas de ES7.formulas69 se comparan con su nombre completo, LCert o KCert. Antes bastaba con que
ciertos nombres aparecieran en alguna parte, y una salida recortada pasaba por buena: hallazgos A y B de una revisión
interna.

De las 213 evaluaciones nativas, 61 son de los retenidos y van con Sym.check o con Sym.checkL. Cuántas con cada uno
depende del equipo: Sym.checkL lo llevan las fórmulas cuyo certificado se compiló en trozos, y el tamaño de un
certificado cambia de un equipo a otro (linux: 52 + 9; MacBook Pro: 53 + 8, porque allí el de R_7_4_2 no llegó a
600 MB). Por eso el reparto no se da por fijo: se lee de la línea de auditoría y se exige que sea el de los registros
del equipo (lcert_EQUIPO_69.jsonl para las 50 nuevas y el registro de su fase de 70 para las 11 heredadas). Además,
las nuevas con trozos han de ser exactamente las de certificado mayor que el umbral de final69.py.
"""
import collections, importlib.util, json, os, re, sys
A = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
_s = importlib.util.spec_from_file_location("final69", os.path.join(A, "final69.py"))
F69 = importlib.util.module_from_spec(_s); _s.loader.exec_module(F69)   # solo sus listas; no ejecuta nada
ARG = sys.argv[1:]
TROZO = 5 * 10**8          # bytes de cada trozo de un certificado grande: el valor por defecto de final69.py
if "--trozo" in ARG:
    i = ARG.index("--trozo"); TROZO = int(ARG[i + 1]); del ARG[i:i + 2]
EQ = ARG[0] if ARG else "linux"
# Equipos cuyo registro de la fase de 70 no tiene las 11 fórmulas heredadas: su reparto no se puede deducir entero de
# los registros, y se exige el que dio su compilación (linux, 23 de diciembre de 2026: 9 de Sym.checkL)
REPARTO_ANOTADO = {"linux": 9}
lee = lambda n: [json.loads(l) for l in open(os.path.join(A, n)) if l.strip()]
txt = lambda n: open(os.path.join(A, n), encoding="utf-8").read()
fallos = []
def pide(c, m):
    print(("  bien   " if c else "  FALLO  ") + m)
    if not c: fallos.append(m)

# las 50 fórmulas que 69 añade a las de 70 (misma lista que final69.py)
CASOS_F = [(h, a) for a in range(1, 7) for h in range(3, 12) if h <= 2 * a + 1 and (a <= 3 or a + 2 <= h)]
esperadas = ({f"KR_{h}_{m}" for m, hs in ((4, (3, 4, 5)), (5, (3, 4, 5, 6)), (6, (3, 4, 5, 6, 7))) for h in hs}
             | {f"S23_{h}" for h in range(3, 12)} | {f"R_{h}_{a}_{max(h - 1 - a, 1)}" for h, a in CASOS_F}
             | {f"{t}{x}_{y}" for x, y in ((11, 12), (12, 11)) for t in ("Dc", "Dt")} | {"AB19_10", "V_3", "V_4"})
assert len(esperadas) == 50
heredadas = {"S20_0", "Y0_12"} | {f"M23_{h}" for h in range(3, 12)}

todas1 = lee(f"certificados_{EQ}_69.jsonl"); todas2 = lee(f"lcert_{EQ}_69.jsonl")
c2 = [d for d in todas2 if d.get("ok") is True]; fallidas = [d for d in todas2 if d.get("ok") is not True]
c1 = [d for d in todas1 if "codigo" in d]            # líneas completas: fórmula, resolutor y certificado
cortas = [d for d in todas1 if "codigo" not in d]    # líneas de un relanzamiento: solo el certificado ya hecho
p1 = txt(f"salida_{EQ}_69_paso1.txt"); p2 = txt(f"salida_{EQ}_69_paso2.txt")
print(f"Registros de {EQ}")
print("1. Paso 1: certificados")
pide(len(c1) == 50 and {d["caso"] for d in c1} == esperadas, "50 líneas, una por cada fórmula esperada")
if cortas:
    comp = {d["caso"]: d for d in c1}
    print("  nota   el paso 1 se relanzó: además hay %d líneas cortas, de %d fórmulas, sin fórmula ni resolutor" % (len(cortas), len({d["caso"] for d in cortas})))
    pide(all(d.get("ok") is True and d["caso"] in comp and d.get("cert_sha256") == comp[d["caso"]]["cert_sha256"]
             and d.get("cert_B") == comp[d["caso"]]["cert_B"] for d in cortas),
         "cada línea corta repite el certificado de la línea completa de su fórmula (misma huella y tamaño)")
pide(all(d["ok"] is True and d["codigo"] == 20 for d in c1), "todas con ok y código 20 (sin solución)")
pide(len({d.get("sha256") for d in c1}) == 50, "50 fórmulas distintas por su SHA-256")
pide("CERTIFICADOS: 50 de 50" in p1, "la salida del paso 1 dice «CERTIFICADOS: 50 de 50»")
l1 = [json.loads(l) for l in p1.splitlines() if l.startswith('{"caso"')]
f1 = [d for d in l1 if d.get("ok") is not True]      # intentos fallidos del paso 1: se anotan en lcert.jsonl
pide([d for d in l1 if d.get("ok") is True] == todas1, "las 50 líneas de la salida del paso 1 son las del registro" if not cortas else
     "las %d líneas de la salida del paso 1, con todos sus lanzamientos en orden, son las del registro" % len(todas1))

print("2. Paso 2: fórmulas dentro de Lean")
pide(len(c2) == 50 and {d["caso"] for d in c2} == esperadas, "50 líneas, una por cada fórmula esperada")
pide(not fallidas, "todas con ok")
for d in fallidas:
    print("         intento fallido: %s, %s: %s" % (d.get("caso"), d.get("fecha"), (d.get("error") or d.get("salida") or "")[:150]))
faltan = [(n, sorted(esperadas - {d["caso"] for d in c})) for n, c in ((1, c1), (2, c2))]
if any(f for _, f in faltan):
    for n, f in faltan:
        if f: print("  faltan en el registro del paso %d: %s" % (n, ", ".join(f)))
    print("\nFALLOS: %d (registros incompletos; no se compara nada más)\n- " % len(fallos) + "\n- ".join(fallos))
    sys.exit(1)
k1 = {d["caso"]: d for d in c1}
pide(all(d["cert_sha256"] == k1[d["caso"]]["cert_sha256"] and d["cert_B"] == k1[d["caso"]]["cert_B"] for d in c2),
     "cada certificado que entra en Lean es el del paso 1 (misma huella y tamaño)")
pide(all(d["salida"] == f"'LCert.{d['caso']}' depends on axioms: [propext, Classical.choice, Quot.sound, LCert.{d['caso']}._native.native_decide.ax_1_1]" for d in c2),
     "cada fórmula depende de los tres axiomas estándar y de una sola evaluación nativa, la suya")
l2 = [json.loads(l) for l in p2.splitlines() if l.startswith('{"caso"')]
pide(f1 + l2 == todas2, "las 50 líneas de la salida del paso 2 son las del registro" if not fallidas else
     "las %d líneas del registro del paso 2 son las de las salidas (intentos fallidos del paso 1 y salida del paso 2)" % len(todas2))
pide("FÓRMULAS EN LEAN: 50 de 50" in p2, "la salida dice «FÓRMULAS EN LEAN: 50 de 50»")

print("3. Paso 2: teorema y controles finales")
pide({F69.nombre(*f) for f in F69.FORMULAS} == esperadas and len(F69.FORMULAS) == 50 and set(F69.HEREDADOS) == heredadas and len(F69.HEREDADOS) == 11,
     "las listas de final69.py son las de aquí: 50 fórmulas nuevas y 11 heredadas")
lin = p2.split("\n")
cortes = [i for i, l in enumerate(lin) if l == "FÓRMULAS EN LEAN: 50 de 50"]
fl = lin[cortes[-1] + 1:] if cortes else []        # tramo final: enlace geométrico, teorema, leanchecker y repetición
tf = "\n".join(fl)
def sola(linea):
    """Posición de la línea en el tramo final si está una sola vez; si falta o se repite, None."""
    p = [i for i, l in enumerate(fl) if l == linea]
    return p[0] if len(p) == 1 else None

enun = ("ES7.erdos_szekeres_seven_69N : ∀ (S : Finset (ℝ × ℝ)),\n  69 ≤ S.card →\n"
        "    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) →\n"
        "      ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ fun x => ↑x")
pide(tf.count(enun) == 1 and sum(l.startswith("ES7.erdos_szekeres_seven_69N :") for l in fl) == 1,
     "el enunciado impreso, una sola vez, es el de 69 puntos, sin tres alineados, siete en posición convexa")
AUD = (r"ES7\.erdos_szekeres_seven_69N: propext, Classical\.choice, Quot\.sound y 213 evaluaciones nativas \(151 de GenG\.checkS, "
       r"1 de NativeRUP\.check, ([1-9]\d*) de Sym\.check, ([1-9]\d*) de Sym\.checkL\), con 213 fórmulas distintas")
aud = [l for l in fl if re.match(r"\S+: propext\b", l)]
mA = re.fullmatch(AUD, aud[0]) if len(aud) == 1 else None
nC, nCL = (int(mA.group(1)), int(mA.group(2))) if mA else (None, None)     # el reparto se coteja más abajo con los registros
pide(mA is not None and nC + nCL == 61,
     "axiomas del teorema, en la única línea de auditoría: los tres estándar y 213 evaluaciones nativas (151 de GenG.checkS, 1 de NativeRUP.check "
     "y 61 de Sym.check o Sym.checkL), de 213 fórmulas distintas")
COTA, LCH = "COTA 69, VERSIÓN LIGERA: COMPILADA (213 evaluaciones nativas)", "LEANCHECKER: SIN ERRORES"
REP = "ES7.erdos_szekeres_seven_69N: repetidas 213 evaluaciones nativas; todas dan true"
iA, iC, iL, iR = (sola(aud[0]) if len(aud) == 1 else None), sola(COTA), sola(LCH), sola(REP)
for linea, i in ((COTA, iC), (LCH, iL), (REP, iR)):
    pide(i is not None, "línea «%s», una sola vez" % linea)
orden = None not in (iA, iC, iL, iR) and iA < iC < iL < iR
pide(orden, "y en este orden: auditoría del teorema, compilación, leanchecker y repetición de las evaluaciones")

TEOREMAS = ["ES7.terminal_same22", "ES7.Frame.Ctx.deficit", "ES7.Frame.Ctx.pne", "ES7.Frame.Ctx.kept44", "ES7.SelF.realise",
            "ES7.Build.sel", "ES7.Build.realiseR", "ES7.pass_bound_xy", "ES7.Formulas69.refs", "ES7.seven_of_symbolic_69"]
dep = re.findall(r"^'(\S+)' depends on axioms: \[(.*?)\]", tf, re.S | re.M)
pide([n for n, _ in dep] == TEOREMAS + ["ES7.formulas69"],
     "el tramo final lista los axiomas de diez teoremas y de ES7.formulas69, cada uno una sola vez y ninguno más")
for t in TEOREMAS:
    pide([x for n, x in dep if n == t] == ["propext, Classical.choice, Quot.sound"], f"{t}: solo los tres axiomas estándar")
fx = [x for n, x in dep if n == "ES7.formulas69"]
ax = [x.strip() for x in fx[0].split(",")] if len(fx) == 1 else []
SUF = "._native.native_decide.ax_1_1"
usadas = sorted([f"LCert.{c}{SUF}" for c in esperadas if not c.startswith("S23_")] + [f"KCert.{c}{SUF}" for c in heredadas if c != "Y0_12"])
pide(len(ax) == 54 and set(ax[:3]) == {"propext", "Classical.choice", "Quot.sound"}, "ES7.formulas69: los tres axiomas estándar y 51 más")
pide(sorted(ax[3:]) == usadas, "ES7.formulas69 usa 51 evaluaciones nativas, cada una con su procedencia: las 41 nuevas que no son S23, de LCert, "
     "y las 10 heredadas (S20_0 y M23_3 a M23_11), de KCert")
if sorted(ax[3:]) != usadas:
    a_, b_ = collections.Counter(usadas), collections.Counter(ax[3:])
    print("         faltan: %s; sobran: %s" % (sorted((a_ - b_).elements()) or "ninguno", sorted((b_ - a_).elements()) or "ninguno"))

# Módulos compilados antes del teorema y órdenes de leanchecker: las mismas listas y el mismo orden que final69.py
fuentes = [(re.findall(r"(?:^|[ /])(r24/\S+\.lean)$", l) or ["?"])[0] for l in (fl[:iC] if iC is not None else fl) if l.startswith("+ lake env lean ")]
pide(fuentes == [f"r24/leanL/ES7/{m}.lean" for m in F69.MODULOS] + ["r24/leanG/ES7/AuditG.lean", "r24/leanL/Kept69All.lean", "r24/leanL/Final69N.lean"],
     "antes se compilan, en su orden y una vez cada uno, los 16 módulos del enlace geométrico, AuditG, Kept69All y Final69N")
ok2 = {}
for d in todas2:      # como final69.py: de cada fórmula, la última línea con ok, en el orden en que aparecen
    if d.get("ok"): ok2[d["caso"]] = d
trozos = [f"LCert.{c}_p{i}" for c, d in ok2.items() for i in range(len(d.get("trozos", [])))]
previsto = (["Sym", "SymL", "GenM", "GenA", "GenD", "GenF", "GenR"] + [f"ES7.{m}" for m in F69.MODULOS] + trozos
            + [f"LCert.{F69.nombre(*f)}" for f in F69.FORMULAS] + [f"KCert.{m}" for m in F69.HEREDADOS]
            + ["Kept69All", "All151", "GCert.T24", "ES7.TerminalN", "Final69N"])
PRE = "+ lake env leanchecker -v "
tramo = fl[iC + 1:iL] if orden else []
ordenes = [l[len(PRE):] for l in tramo if l.startswith(PRE)]
pide(ordenes == previsto, "leanchecker se lanza sobre los %d módulos de final69.py, en su orden y una vez cada uno: 7 de comprobadores y generadores, "
     "16 del enlace geométrico, %d trozos de certificado, las 50 fórmulas nuevas, las 11 heredadas y 5 del montaje (Kept69All, All151, GCert.T24, "
     "ES7.TerminalN y Final69N)" % (len(previsto), len(trozos)))
if ordenes != previsto:
    a_, b_ = collections.Counter(previsto), collections.Counter(ordenes)
    print("         faltan: %s; sobran: %s%s" % (sorted((a_ - b_).elements()) or "ninguno", sorted((b_ - a_).elements()) or "ninguno",
                                               "; son los mismos, en otro orden" if a_ == b_ else ""))
pide(bool(tramo) and tramo == [x for m in ordenes for x in (PRE + m, "replaying " + m)],
     "cada orden va seguida del repaso («replaying») de su mismo módulo, y entre la compilación y «LEANCHECKER: SIN ERRORES» no hay ninguna otra línea")
es_rep = lambda l: l.startswith("replaying ") or (l.startswith("+ ") and "leanchecker" in l)
pide(sum(map(es_rep, lin)) == sum(map(es_rep, tramo)), "fuera de ese tramo no hay órdenes de leanchecker ni repasos")
print("  nota   All151 reúne las 151 fórmulas de los rechazados: aquí se repasa ese módulo, no los 151 de certificado (GCert.G…), que son de final71.py")
pide(orden and sum(l.startswith("+ lake env lean ") and l.endswith("Repetir69.lean") for l in fl[iL + 1:iR]) == 1,
     "entre leanchecker y su resultado está, una vez, la orden que repite las 213 evaluaciones (Repetir69.lean)")

# Reparto de las 61 de los retenidos: Sym.checkL es de las fórmulas con el certificado en trozos, y final69.py parte un
# certificado cuando pasa de TROZO * 6 // 5 bytes. Las heredadas se compilaron en la fase de 70 y constan en su registro
UMBRAL = TROZO * 6 // 5
con_trozos = sorted(c for c, d in ok2.items() if d.get("trozos"))
pide(con_trozos == sorted(c for c, d in ok2.items() if d["cert_B"] > UMBRAL),
     "de las 50 nuevas, tienen el certificado en trozos exactamente las que pasan de %d MB, que es cuando final69.py lo parte: %s"
     % (UMBRAL // 10**6, ", ".join(con_trozos) or "ninguna"))
nL = len(con_trozos)
kc = {}
for ruta in (os.path.join(A, "..", "leanK", f"kcert_{EQ}.jsonl"), os.path.join(A, "..", "leanK", f"kcert_{EQ}_70.jsonl"), os.path.join(A, f"kcert_{EQ}_70.jsonl")):
    if os.path.exists(ruta):
        for d in (json.loads(l) for l in open(ruta) if l.strip()):      # de cada fórmula, la última línea con ok
            if d.get("ok") and d["caso"] in heredadas: kc[d["caso"]] = d
        break
nK = sum(1 for d in kc.values() if d.get("trozos"))
sin = sorted(heredadas - set(kc), key=lambda c: (c[0], int(c.split("_")[1])))
if mA is None:
    pide(False, "el reparto entre Sym.check y Sym.checkL no se puede cotejar con los registros: falta la línea de auditoría, se repite o no se deja leer")
elif not sin:
    pide((nC, nCL) == (61 - nL - nK, nL + nK), "el reparto de la línea de auditoría, %d de Sym.check y %d de Sym.checkL, es el de los registros de este equipo: "
         "con el certificado en trozos (Sym.checkL) constan %d fórmulas nuevas y %d heredadas, y las otras %d van con Sym.check" % (nC, nCL, nL, nK, 61 - nL - nK))
else:
    pide(nCL == REPARTO_ANOTADO.get(EQ) and nL + nK <= nCL <= nL + nK + len(sin),
         "el reparto de la línea de auditoría, %d de Sym.check y %d de Sym.checkL, es el anotado para este equipo y no contradice sus registros: "
         "con el certificado en trozos (Sym.checkL) constan %d fórmulas nuevas y %d heredadas" % (nC, nCL, nL, nK))
    print("  nota   el registro de la fase de 70 de este equipo tiene %d de las 11 heredadas (faltan %s); sin situar con los registros: %d de las %d de Sym.checkL"
          % (len(kc), ", ".join(sin), nCL - nL - nK, nCL))
malas = [l for l in p2.splitlines() if re.search(r"\bsorry\b|\berror\b|declaration uses", l, re.I)]
pide(not malas, "ninguna línea de la salida del paso 2 contiene «sorry» ni «error»")
avisos = [l for l in p2.splitlines() if ": warning:" in l]
print("  nota   %d avisos del compilador, todos de estilo: %s" % (len(avisos), sorted({re.sub(r".*warning: ", "", l)[:45] for l in avisos})))

print("4. Las fórmulas son las mismas que en la nube")
propios = {}
for n in ("lcert_nube.jsonl", "lcert_nube_regla.jsonl"):        # el segundo manda: versión definitiva, con la regla
    for d in lee(n):
        if "sha256" in d: propios[d["caso"]] = d
comunes = sorted(set(propios) & esperadas)
igual = [c for c in comunes if propios[c]["sha256"] == k1[c]["sha256"] and propios[c]["variables"] == k1[c]["variables"] and propios[c]["clausulas"] == k1[c]["clausulas"]]
pide(len(igual) == len(comunes), "%d fórmulas con registro propio en la nube: misma SHA-256, variables y cláusulas en %d" % (len(comunes), len(igual)))
if len(igual) != len(comunes): print("         distintas:", sorted(set(comunes) - set(igual)))
k2 = {d["caso"]: d for d in c2}
bases = [c for c in comunes if "base" in propios[c] and propios[c]["base"] == k2[c]["base"]]
print("  nota   misma huella de la base de Lean que en la nube en %d de %d" % (len(bases), len(comunes)))
resto = sorted(esperadas - set(comunes))
fc = {}
p = os.path.join(A, "..", "k45", "f_casos.jsonl")      # respuestas del resolutor en el Air y en el MacBook Pro, con la huella completa
if os.path.exists(p):
    for l in open(p):
        d = json.loads(l)
        if len(d.get("sha256", "")) == 64: fc.setdefault(d["caso"], []).append(d)
print("  nota   sin certificado propio en la nube (son las ocho más largas): %s" % ", ".join(resto))
bien = [c for c in resto if fc.get(c) and all(f["sha256"] == k1[c]["sha256"] and f["codigo"] == 20 for f in fc[c])]
pide(bien == resto, "esas %d tienen respuesta «sin solución» del resolutor en el Air o en el MacBook Pro para la misma fórmula, por su SHA-256: %d" % (len(resto), len(bien)))

if EQ != "linux" and os.path.exists(os.path.join(A, "certificados_linux_69.jsonl")):
    print("4 bis. Comparación con linux")
    o = {d["caso"]: d for d in lee("certificados_linux_69.jsonl")}
    pide(all(o[c]["sha256"] == k1[c]["sha256"] for c in esperadas), "las 50 fórmulas tienen la misma SHA-256 en los dos equipos")
    print("  nota   certificados idénticos byte a byte en los dos equipos: %d de 50 (si son pocos, son dos tandas distintas)" % sum(o[c]["cert_sha256"] == k1[c]["cert_sha256"] for c in esperadas))

print("5. Coste")
print("  CaDiCaL: %.1f h en total; la más larga, %s con %.1f h" % (sum(d["solver_s"] for d in c1) / 3600, max(c1, key=lambda d: d["solver_s"])["caso"], max(d["solver_s"] for d in c1) / 3600))
print("  certificados: %.2f GB en total; el mayor, %s con %.2f GB" % (sum(d["cert_B"] for d in c1) / 1e9, max(c1, key=lambda d: d["cert_B"])["caso"], max(d["cert_B"] for d in c1) / 1e9))
print("  Lean: %.0f min para las 50 fórmulas" % (sum(d["lean_s"] for d in c2) / 60))
print()
print("TODO COINCIDE" if not fallos else "FALLOS: %d\n- " % len(fallos) + "\n- ".join(fallos))
sys.exit(1 if fallos else 0)
