#!/usr/bin/env python3
"""Repasa los registros que un equipo devolvió de las fases de 71 y de 70 (no repite ningún cálculo).

  python3 comprobar_registros_71_70.py [EQUIPO] [--trozo BYTES] > comprobacion_registros_71_70_EQUIPO.txt

EQUIPO es pro si no se dice otro. Es el compañero de comprobar_registros_69.py para las dos fases anteriores, con el
mismo criterio: inventario exacto y nada dado por bueno porque un nombre aparezca en alguna parte. Lee

  ../leanG/certificados_EQUIPO_71.jsonl, casos_lean_EQUIPO_71.jsonl y salida_EQUIPO_71.txt
  ../leanK/certificados_EQUIPO_70.jsonl, kcert_EQUIPO_70.jsonl, salida_EQUIPO_70_paso1.txt y salida_EQUIPO_70_paso2.txt

y acaba con «TODO COINCIDE» o con la lista de fallos. Los registros de 71 de linux y del Air son de una versión
anterior de final71.py, con otros nombres y sin el repaso de los 151 módulos de certificado: no pasan por aquí.

De cada fase se mira:

- paso 1: una línea por fórmula, todas sin solución (código 20), y que la salida guardada sea la del registro;
- paso 2: cada fórmula dentro de Lean, con el certificado del paso 1 y una sola evaluación nativa, la suya;
- tramo final (lo que sigue a la última línea «CASOS EN LEAN: 151 de 151» o «FÓRMULAS EN LEAN: 24 de 24»): los
  módulos compilados, el enunciado, la línea de auditoría, los axiomas de cada teorema que se imprime, las órdenes de
  leanchecker que lanzan final71.py y final70.py, una por una y cada una seguida del repaso de su mismo módulo, y la
  repetición de las evaluaciones nativas.

En la fase de 70 hay tres cosas que dependen del equipo y que por eso no se dan por fijas:

- El reparto de las 24 fórmulas entre Sym.check y Sym.checkL: se lee de la línea de auditoría y se exige que
  Sym.checkL lleve exactamente las que tienen el certificado en trozos en el registro.
- Un certificado que el equipo ya tenía antes de la tanda: el paso 1 lo anota con una línea corta, sin fórmula ni
  resolutor. Solo se admite si su huella y su tamaño son los que constaban de antes (CERTIFICADOS_PREVIOS).
- Un lanzamiento anterior que se paró: la salida del paso 2 es la de todos sus lanzamientos, unidas en orden. Solo
  se admite uno que se parase en la auditoría de Final70N por un certificado en más de 32 trozos, que #native_audit
  no lee (rechaza la lista: Lean escribe de otra forma las de más de 32 elementos), si después esa fórmula se volvió a
  compilar en 32 o menos. Cualquier otro final anterior cuenta como fallo, para que lo valore una persona.
"""
import collections, importlib.util, json, os, re, sys
A = os.path.dirname(os.path.abspath(__file__))
G71, K70 = os.path.join(A, "..", "leanG"), os.path.join(A, "..", "leanK")
sys.dont_write_bytecode = True
_s = importlib.util.spec_from_file_location("final70", os.path.join(K70, "final70.py"))
F70 = importlib.util.module_from_spec(_s); _s.loader.exec_module(F70)   # solo sus listas; no ejecuta nada
ARG = sys.argv[1:]
TROZO = 5 * 10**8          # bytes de cada trozo de un certificado grande: el valor por defecto de final70.py
if "--trozo" in ARG:
    i = ARG.index("--trozo"); TROZO = int(ARG[i + 1]); del ARG[i:i + 2]
EQ = ARG[0] if ARG else "pro"
MAX_TROZOS = 32            # lo más que lee #native_audit en una lista de trozos
# Certificados que un equipo ya tenía antes de su tanda de 70, con la huella y el tamaño anotados entonces.
# MacBook Pro: el de M23_10, hecho allí por subcasos el 23 de diciembre de 2026
CERTIFICADOS_PREVIOS = {"pro": {"M23_10": ("1e0c344bf0e5f78cbec66ddc0f261986cc79997cd27c05d6e869ff0671025d13", 19465799888)}}
lee = lambda d, n: [json.loads(l) for l in open(os.path.join(d, n), encoding="utf-8") if l.strip()]
txt = lambda d, n: open(os.path.join(d, n), encoding="utf-8").read()
fallos = []
def pide(c, m):
    print(("  bien   " if c else "  FALLO  ") + m)
    if not c: fallos.append(m)
def difiere(previsto, hay):
    a_, b_ = collections.Counter(previsto), collections.Counter(hay)
    print("         faltan: %s; sobran: %s%s" % (", ".join(sorted((a_ - b_).elements())[:8]) or "ninguno", ", ".join(sorted((b_ - a_).elements())[:8]) or "ninguno",
                                               "; son los mismos, en otro orden" if a_ == b_ else ""))
json_de = lambda t: [json.loads(l) for l in t.split("\n") if l.startswith('{"caso"')]
ESTANDAR = "propext, Classical.choice, Quot.sound"
SUF = "._native.native_decide.ax_1_1"
PRE = "+ lake env leanchecker -v "
es_rep = lambda l: l.startswith("replaying ") or (l.startswith("+ ") and "leanchecker" in l)
def fuente(l):
    """De una orden «+ lake env lean … X.lean», la fuente: desde r24/ si es del repositorio; si no, carpeta y archivo."""
    u = l.split()[-1]
    return u[u.index("r24/"):] if re.search(r"(^|/)r24/", u) else "/".join(u.split("/")[-2:])
ENUNCIADO = ("ES7.erdos_szekeres_seven_%dN : ∀ (S : Finset (ℝ × ℝ)),\n  %d ≤ S.card →\n"
             "    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) →\n"
             "      ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ fun x => ↑x")


def tramo_final(p, marca):
    """Las líneas que siguen a la última línea igual a `marca`, y una función que da la posición de una línea en ese
    tramo si está una sola vez (None si falta o se repite)."""
    lin = p.split("\n")
    cortes = [i for i, l in enumerate(lin) if l == marca]
    fl = lin[cortes[-1] + 1:] if cortes else []
    def sola(linea):
        q = [i for i, l in enumerate(fl) if l == linea]
        return q[0] if len(q) == 1 else None
    return lin, fl, sola


def inventario(lin, fl, iC, iL, orden, previsto, que):
    """Las órdenes de leanchecker entre la compilación y su línea final son las previstas, cada una con su repaso."""
    tramo = fl[iC + 1:iL] if orden else []
    ordenes = [l[len(PRE):] for l in tramo if l.startswith(PRE)]
    pide(ordenes == previsto, "leanchecker se lanza sobre los %d módulos previstos, en su orden y una vez cada uno: %s" % (len(previsto), que))
    if ordenes != previsto: difiere(previsto, ordenes)
    pide(bool(tramo) and tramo == [x for m in ordenes for x in (PRE + m, "replaying " + m)],
         "cada orden va seguida del repaso («replaying») de su mismo módulo, y entre la compilación y la línea final de leanchecker no hay ninguna otra línea")
    pide(sum(map(es_rep, lin)) == sum(map(es_rep, tramo)), "fuera de ese tramo no hay órdenes de leanchecker ni repasos")


# ─────────────────────────────────────────────── Cota 71 ───────────────────────────────────────────────
CASOS = [(k, h) for k in range(19) for h in range(max(1, 3 - k), min(11, 19 - k) + 1)]      # como final71.py
G = ["G%d_%d" % c for c in CASOS]
assert len(G) == 151
t1 = lee(G71, f"certificados_{EQ}_71.jsonl"); t2 = lee(G71, f"casos_lean_{EQ}_71.jsonl"); p = txt(G71, f"salida_{EQ}_71.txt")
print(f"Registros de {EQ}: cota 71")
print("1. Paso 1: certificados de los 151 casos de los rechazados")
pide(len(t1) == 151 and sorted(d["caso"] for d in t1) == sorted(G), "151 líneas, una por cada caso G(k, h) previsto")
pide(all(d.get("ok") is True and d.get("codigo") == 20 for d in t1), "todas con ok y código 20 (sin solución)")
pide(len({d.get("sha256") for d in t1}) == 151, "151 fórmulas distintas por su SHA-256")
partes = p.split("\nbiblioteca nativa: ")
pide(len(partes) == 2 and json_de(partes[0]) == t1, "las 151 líneas de la salida, antes de compilar el comprobador, son las del registro")
res = [re.fullmatch(r"RESUMEN: nuevos (\d+) de (\d+) \| ya hechos (\d+)", l) for l in p.split("\n") if l.startswith("RESUMEN:")]
pide(bool(res) and None not in res and all(m.group(1) == m.group(2) for m in res) and int(res[-1].group(1)) + int(res[-1].group(3)) == 151,
     "el paso 1 termina con los 151 certificados hechos y ninguno fallido («%s»)" % "», «".join(m.group(0) if m else "?" for m in res))
k1 = {d["caso"]: d for d in t1}
for otro in ("linux", "macbook-air"):
    r = os.path.join(G71, f"certificados_{otro}.jsonl")
    if EQ != otro and os.path.exists(r) and len(k1) == 151:
        o = {d["caso"]: d for d in lee(G71, f"certificados_{otro}.jsonl")}
        pide(set(o) == set(k1) and all(o[c]["sha256"] == k1[c]["sha256"] and o[c]["variables"] == k1[c]["variables"] and o[c]["clausulas"] == k1[c]["clausulas"] for c in k1),
             f"las 151 fórmulas tienen la misma SHA-256, variables y cláusulas que en {otro}")
        print("  nota   certificados idénticos byte a byte a los de %s: %d de 151" % (otro, sum(o[c]["cert_sha256"] == k1[c]["cert_sha256"] for c in k1 if c in o)))

print("2. Paso 2: los 151 casos dentro de Lean")
pide(len(t2) == 151 and sorted(d["caso"] for d in t2) == sorted(G), "151 líneas, una por cada caso previsto")
pide(all(d.get("ok") is True for d in t2), "todas con ok")
pide(all(d["caso"] in k1 and d["cert_sha256"] == k1[d["caso"]]["cert_sha256"] and d["cert_B"] == k1[d["caso"]]["cert_B"] for d in t2),
     "cada certificado que entra en Lean es el del paso 1 (misma huella y tamaño)")
pide(all(d["salida"] == "'GCert.g%s' depends on axioms: [%s, GCert.g%s%s]" % (d["caso"][1:], ESTANDAR, d["caso"][1:], SUF) for d in t2),
     "cada caso depende de los tres axiomas estándar y de una sola evaluación nativa, la suya")
pide(len({d.get("base") for d in t2}) == 1, "los 151 se compilaron con el mismo Lean, GenG y CheckG (una sola huella de base)")
pide(len(partes) == 2 and json_de(partes[1]) == t2, "las 151 líneas de la salida, tras compilar el comprobador, son las del registro")

print("3. Teorema y controles finales")
lin, fl, sola = tramo_final(p, "CASOS EN LEAN: 151 de 151")
tf = "\n".join(fl)
pide(bool(fl), "la salida dice «CASOS EN LEAN: 151 de 151»")
pide(tf.count(ENUNCIADO % (71, 71)) == 1 and sum(l.startswith("ES7.erdos_szekeres_seven_71N :") for l in fl) == 1,
     "el enunciado impreso, una sola vez, es el de 71 puntos, sin tres alineados, siete en posición convexa")
AUD = "ES7.erdos_szekeres_seven_71N: propext, Classical.choice, Quot.sound y 152 evaluaciones nativas (151 de GenG.checkS, 1 de NativeRUP.check), con 152 fórmulas distintas"
pide([l for l in fl if re.match(r"\S+: propext\b", l)] == [AUD],
     "axiomas del teorema, en la única línea de auditoría: los tres estándar y 152 evaluaciones nativas (151 de GenG.checkS y 1 de NativeRUP.check), de 152 fórmulas distintas")
COTA, LCH = "COTA 71, VERSIÓN LIGERA: COMPILADA (152 evaluaciones nativas)", "LEANCHECKER: 158 módulos sin errores"
REP = "ES7.erdos_szekeres_seven_71N: repetidas 152 evaluaciones nativas; todas dan true"
iA, iC, iL, iR = sola(AUD), sola(COTA), sola(LCH), sola(REP)
for linea, i, clase in ((COTA, iC, r"COTA "), (LCH, iL, r"LEANCHECKER"), (REP, iR, r"\S+: repetidas ")):      # y ninguna otra de su clase en toda la salida
    pide(i is not None and sum(bool(re.match(clase, l)) for l in lin) == 1, "línea «%s», una sola vez" % linea)
orden = None not in (iA, iC, iL, iR) and iA < iC < iL < iR
pide(orden, "y en este orden: auditoría del teorema, compilación, leanchecker y repetición de las evaluaciones")
dep = re.findall(r"^'(\S+)' depends on axioms: \[(.*?)\]", tf, re.S | re.M)
pide([(n, [x.strip() for x in a.split(",")]) for n, a in dep] ==
     [("NativeRUP.sound", ESTANDAR.split(", ")), ("ES7.T24.unsat_native", ESTANDAR.split(", ") + ["ES7.T24.unsat_native._native.native_decide.ax_1"])],
     "el tramo final lista los axiomas de dos teoremas y ninguno más: NativeRUP.sound, solo los tres estándar; ES7.T24.unsat_native, esos tres y su evaluación nativa")
antes = fl[:iC] if iC is not None else fl
pide([fuente(l) for l in antes if l.startswith("+ lake env lean ")] ==
     ["r24/leanG/ES7/AuditG.lean", "r24/leanG/VerifyAudit.lean", "r24/leanG/ES7/AllG.lean", "r24/leanG/All151.lean", "r24/leanG/ES7/NativeRUP.lean", "GCert/T24.lean",
      "r24/leanG/ES7/TerminalN.lean", "r24/leanG/Final71N.lean"] and [l for l in antes if l.startswith("+ lake build ")] == ["+ lake build ES7.TerminalModel"],
     "antes se compilan, en su orden y una vez cada uno: AuditG, VerifyAudit (las pruebas de la propia auditoría), AllG, All151, NativeRUP, GCert/T24, TerminalN y Final71N")
inventario(lin, fl, iC, iL, orden, ["CheckG"] + ["GCert." + g for g in G] + ["ES7.AllG", "All151", "ES7.NativeRUP", "GCert.T24", "ES7.TerminalN", "Final71N"],
           "CheckG, los 151 de certificado (GCert.G…), AllG, All151, NativeRUP, GCert.T24, TerminalN y Final71N")
pide(orden and [fuente(l) for l in fl[iL + 1:iR] if l.startswith("+ ")] == ["lean/Repetir.lean"],
     "entre leanchecker y su resultado está, una vez, la orden que repite las 152 evaluaciones (Repetir.lean), y ninguna otra")
malas = [l for l in p.split("\n") if not l.startswith('{"caso"') and re.search(r"\bsorry\b|\berror\b|declaration uses", l, re.I)]
pide(not malas, "ninguna línea de la salida contiene «sorry» ni «error»")
if t1 and t2: print("  coste  CaDiCaL: %.1f h en total; el más largo, %s con %.1f h. Certificados: %.2f GB. Lean: %.0f min para los 151 casos"
      % (sum(d["solver_s"] for d in t1) / 3600, max(t1, key=lambda d: d["solver_s"])["caso"], max(d["solver_s"] for d in t1) / 3600,
         sum(d["cert_B"] for d in t1) / 1e9, sum(d["segundos"] for d in t2) / 60))

# ─────────────────────────────────────────────── Cota 70 ───────────────────────────────────────────────
F = [F70.nombre(*f) for f in F70.FORMULAS]
assert len(F) == len(set(F)) == 24
t1 = lee(K70, f"certificados_{EQ}_70.jsonl"); t2 = lee(K70, f"kcert_{EQ}_70.jsonl")
p1 = txt(K70, f"salida_{EQ}_70_paso1.txt"); p2 = txt(K70, f"salida_{EQ}_70_paso2.txt")
print(f"\nRegistros de {EQ}: cota 70")
print("1. Paso 1: certificados de las 24 fórmulas de los retenidos")
c1 = [d for d in t1 if "codigo" in d]; cortas = [d for d in t1 if "codigo" not in d]
k1 = {d["caso"]: d for d in cortas}; k1.update({d["caso"]: d for d in c1})      # de cada fórmula, su línea completa si la tiene
pide(set(k1) == set(F) and len(c1) == len({d["caso"] for d in c1}), "las 24 fórmulas previstas tienen línea, ninguna otra la tiene y ninguna tiene dos líneas completas")
pide(all(d.get("ok") is True and d["codigo"] == 20 for d in c1), "las %d líneas completas, con ok y código 20 (sin solución)" % len(c1))
pide(len({d["sha256"] for d in c1}) == len(c1), "%d fórmulas distintas por su SHA-256" % len(c1))
comp = {d["caso"]: d for d in c1}
solo_corta = sorted({d["caso"] for d in cortas} - set(comp))
if [d for d in cortas if d["caso"] in comp]:
    pide(all(d.get("ok") is True and d.get("cert_sha256") == comp[d["caso"]]["cert_sha256"] and d.get("cert_B") == comp[d["caso"]]["cert_B"] for d in cortas if d["caso"] in comp),
         "cada línea corta de una fórmula con línea completa repite su certificado (misma huella y tamaño)")
previos = CERTIFICADOS_PREVIOS.get(EQ, {})
for c in solo_corta:
    ls = [d for d in cortas if d["caso"] == c]
    pide(c in previos and all(d.get("ok") is True and (d.get("cert_sha256"), d.get("cert_B")) == previos[c] for d in ls),
         "%s no tiene línea completa: su certificado no se calculó en esta tanda. Es el que este equipo tenía anotado de antes, por su SHA-256 y su tamaño (%.1f GB)"
         % (c, ls[0].get("cert_B", 0) / 1e9))
l1 = json_de(p1)
f1 = [d for d in l1 if d.get("ok") is not True]      # intentos fallidos del paso 1: final70.py los anota en kcert.jsonl
pide([d for d in l1 if d.get("ok") is True] == t1, "las %d líneas de la salida del paso 1, con todos sus lanzamientos en orden, son las del registro" % len(t1))
n1 = [l for l in p1.split("\n") if l.startswith("CERTIFICADOS:")]
pide(bool(n1) and all(re.fullmatch(r"CERTIFICADOS: (\d+) de \1", l) for l in n1) and sum(int(l.split()[1]) for l in n1) == len(t1),
     "cada lanzamiento del paso 1 termina con todos sus certificados («%s»)" % "», «".join(n1))

print("2. Paso 2: las 24 fórmulas dentro de Lean")
fallidas = [d for d in t2 if d.get("ok") is not True]
pide(not fallidas, "todas las líneas del registro, con ok")
for d in fallidas:
    print("         intento fallido: %s, %s: %s" % (d.get("caso"), d.get("fecha"), (d.get("error") or d.get("salida") or "")[:150]))
ok2 = {}
for d in t2:      # como final70.py: de cada fórmula, la última línea con ok, en el orden en que aparecen
    if d.get("ok"): ok2[d["caso"]] = d
pide(set(ok2) == set(F), "las 24 fórmulas previstas tienen línea con ok, y ninguna otra")
veces = collections.Counter(d["caso"] for d in t2 if d.get("ok"))
for c in sorted(c for c in veces if veces[c] > 1):
    print("  nota   %s se compiló %d veces; cuenta la última: %s" % (c, veces[c], ", ".join("%s, %d trozos" % (d.get("fecha"), len(d.get("trozos", []))) for d in t2 if d["caso"] == c and d.get("ok"))))
pide(all(d["caso"] in k1 and d["cert_sha256"] == k1[d["caso"]]["cert_sha256"] and d["cert_B"] == k1[d["caso"]]["cert_B"] for d in t2),
     "cada certificado que entra en Lean es el del paso 1 (misma huella y tamaño)")
pide(all(d.get("salida") == "'KCert.%s' depends on axioms: [%s, KCert.%s%s]" % (d["caso"], ESTANDAR, d["caso"], SUF) for d in t2),
     "cada fórmula depende de los tres axiomas estándar y de una sola evaluación nativa, la suya")
pide(f1 + json_de(p2) == t2, "las %d líneas de la salida del paso 2, con todos sus lanzamientos en orden, son las del registro" % len(t2))
UMBRAL = TROZO * 6 // 5
con_trozos = [c for c in F if ok2.get(c, {}).get("trozos")]
pide(con_trozos == [c for c in F if c in ok2 and ok2[c]["cert_B"] > UMBRAL],
     "tienen el certificado en trozos exactamente las que pasan de %d MB, que es cuando final70.py lo parte: %s"
     % (UMBRAL // 10**6, ", ".join("%s (%d)" % (c, len(ok2[c]["trozos"])) for c in con_trozos) or "ninguna"))
pide(all(len(d.get("trozos", [])) <= MAX_TROZOS for d in ok2.values()), "ninguna lista de trozos pasa de %d, que es lo más que lee #native_audit" % MAX_TROZOS)

print("3. Lanzamientos del paso 2, teorema y controles finales")
lin, fl, sola = tramo_final(p2, "FÓRMULAS EN LEAN: 24 de 24")
tf = "\n".join(fl)
pide(bool(fl), "la salida dice «FÓRMULAS EN LEAN: 24 de 24»")
ini = [i for i, l in enumerate(lin) if re.fullmatch(r"\+ lake env lean .*genM/Sym\.lean", l)]      # primera orden de final70.py
pide(bool(ini) and ini[0] == 0, "la salida empieza con la primera orden de final70.py; lanzamientos: %d" % len(ini))
ultimo = lin[ini[-1]:] if ini else lin
pide(len(lin) - len(fl) > (ini[-1] if ini else 0), "el tramo final es del último lanzamiento")
for n, (a, b) in enumerate(zip(ini, ini[1:]), 1):
    L = lin[a:b]; T = "\n".join(L)
    m = re.search(r"error: Dependencia inesperada \(certificado\): KCert\.(\w+)\._native\.native_decide\.ax_1_1 ", T)
    c = m.group(1) if m else None
    k = len(set(re.findall(r"\bKCert\.c%s_p(\d+)\b" % c, T))) if c else 0
    antes_ = [len(d.get("trozos", [])) for d in t2 if d["caso"] == c and d.get("ok")]
    err = [l for l in L[:-1] if not l.startswith('{"caso"') and re.search(r"\berror\b|\bsorry\b", l, re.I)]      # sin la línea con que termina final70.py
    pide(c is not None and len(err) == 1 and L[-1] == "ERROR: código 1" and not any(es_rep(l) or l.startswith(("COTA ", "LEANCHECKER")) for l in L)
         and k > MAX_TROZOS and len(antes_) >= 2 and antes_[0] == k and antes_[-1] <= MAX_TROZOS and "\n".join(L).count("Final70N.lean:") == 1,
         "lanzamiento %d de %d, anterior al último: se paró en la auditoría de Final70N, sin llegar a leanchecker, y su único error es que el certificado de %s "
         "iba en %d trozos, más de los %d que lee #native_audit; el registro tiene esa compilación y otra posterior en %d"
         % (n, len(ini), c or "?", k, MAX_TROZOS, antes_[-1] if antes_ else 0))
TEOREMAS = []
for m_ in F70.MODULOS:      # los teoremas cuyos axiomas imprime cada módulo, en su orden, leídos de las fuentes
    TEOREMAS += re.findall(r"^#print axioms (\S+)", txt(K70, f"ES7/{m_}.lean"), re.M)
pide(tf.count(ENUNCIADO % (70, 70)) == 1 and sum(l.startswith("ES7.erdos_szekeres_seven_70N :") for l in fl) == 1,
     "el enunciado impreso, una sola vez, es el de 70 puntos, sin tres alineados, siete en posición convexa")
AUD = (r"ES7\.erdos_szekeres_seven_70N: propext, Classical\.choice, Quot\.sound y 176 evaluaciones nativas \(151 de GenG\.checkS, "
       r"1 de NativeRUP\.check, ([1-9]\d*) de Sym\.check, ([1-9]\d*) de Sym\.checkL\), con 176 fórmulas distintas")
aud = [l for l in fl if re.match(r"\S+: propext\b", l)]
mA = re.fullmatch(AUD, aud[0]) if len(aud) == 1 else None
nC, nCL = (int(mA.group(1)), int(mA.group(2))) if mA else (None, None)
pide(mA is not None and nC + nCL == 24,
     "axiomas del teorema, en la única línea de auditoría: los tres estándar y 176 evaluaciones nativas (151 de GenG.checkS, 1 de NativeRUP.check "
     "y 24 de Sym.check o Sym.checkL), de 176 fórmulas distintas")
pide(mA is not None and (nC, nCL) == (24 - len(con_trozos), len(con_trozos)),
     "el reparto de la línea de auditoría%s es el del registro: Sym.checkL en las %d fórmulas con el certificado en trozos y Sym.check en las otras %d"
     % (", %d de Sym.check y %d de Sym.checkL," % (nC, nCL) if mA else "", len(con_trozos), 24 - len(con_trozos)))
COTA, LCH = "COTA 70, VERSIÓN LIGERA: COMPILADA (176 evaluaciones nativas)", "LEANCHECKER: SIN ERRORES"
REP = "ES7.erdos_szekeres_seven_70N: repetidas 176 evaluaciones nativas; todas dan true"
iA, iC, iL, iR = (sola(aud[0]) if len(aud) == 1 else None), sola(COTA), sola(LCH), sola(REP)
for linea, i, clase in ((COTA, iC, r"COTA "), (LCH, iL, r"LEANCHECKER"), (REP, iR, r"\S+: repetidas ")):      # y ninguna otra de su clase en toda la salida
    pide(i is not None and sum(bool(re.match(clase, l)) for l in lin) == 1, "línea «%s», una sola vez" % linea)
orden = None not in (iA, iC, iL, iR) and iA < iC < iL < iR
pide(orden, "y en este orden: auditoría del teorema, compilación, leanchecker y repetición de las evaluaciones")
dep = re.findall(r"^'(\S+)' depends on axioms: \[(.*?)\]", tf, re.S | re.M)
pide([n for n, _ in dep] == TEOREMAS + ["ES7.keptUnsat"],
     "el tramo final lista los axiomas de los %d teoremas que imprimen los módulos y de ES7.keptUnsat, cada uno una sola vez y ninguno más" % len(TEOREMAS))
pide(all(x == ESTANDAR for n, x in dep if n != "ES7.keptUnsat") and len(TEOREMAS) == 12, "esos %d teoremas: solo los tres axiomas estándar" % len(TEOREMAS))
kx = [x for n, x in dep if n == "ES7.keptUnsat"]
ax = [x.strip() for x in kx[0].split(",")] if len(kx) == 1 else []
pide(ax[:3] == ESTANDAR.split(", ") and sorted(ax[3:]) == sorted(f"KCert.{c}{SUF}" for c in F),
     "ES7.keptUnsat usa los tres axiomas estándar y 24 evaluaciones nativas: una por fórmula, todas de KCert")
if sorted(ax[3:]) != sorted(f"KCert.{c}{SUF}" for c in F): difiere([f"KCert.{c}{SUF}" for c in F], ax[3:])
antes = fl[:iC] if iC is not None else fl
pide([fuente(l) for l in antes if l.startswith("+ lake env lean ")] ==
     [f"r24/leanK/ES7/{m_}.lean" for m_ in F70.MODULOS] + ["r24/leanG/ES7/AuditG.lean", "r24/leanK/KeptAll.lean", "r24/leanK/Final70N.lean"],
     "antes se compilan, en su orden y una vez cada uno, los 14 módulos del enlace geométrico, AuditG, KeptAll y Final70N")
trozos = [f"KCert.{c}_p{i}" for c, d in ok2.items() for i in range(len(d.get("trozos", [])))]
inventario(lin, fl, iC, iL, orden, ["Sym", "SymL", "GenM", "GenA", "GenD"] + [f"ES7.{m_}" for m_ in F70.MODULOS] + trozos + [f"KCert.{c}" for c in F]
           + ["KeptAll", "All151", "GCert.T24", "ES7.TerminalN", "Final70N"],
           "5 de comprobadores y generadores, 14 del enlace geométrico, %d trozos de certificado, las 24 fórmulas y 5 del montaje (KeptAll, All151, GCert.T24, "
           "ES7.TerminalN y Final70N)" % len(trozos))
pide(orden and [fuente(l) for l in fl[iL + 1:iR] if l.startswith("+ ")] == ["r24/genG/GenG.lean", "r24/genG/CheckG.lean", "lean/Repetir70.lean"],
     "entre leanchecker y su resultado se compila el comprobador de los rechazados (GenG y CheckG) y está, una vez, la orden que repite las 176 evaluaciones (Repetir70.lean)")
malas = [l for l in ultimo if not l.startswith('{"caso"') and re.search(r"\bsorry\b|\berror\b|declaration uses", l, re.I)]
pide(not malas, "ninguna línea del último lanzamiento contiene «sorry» ni «error»")

print("4. Las fórmulas son las mismas que en otros registros")
propios = collections.defaultdict(list)
for d, n in ((K70, "kcert_nube.jsonl"), (os.path.join(A, "..", "k46"), "m_formulas.jsonl")):
    if os.path.exists(os.path.join(d, n)):
        for x in lee(d, n):
            if len(x.get("sha256", "")) == 64: propios[x["caso"]].append(x)
comunes = [c for c in F if c in propios and c in comp]
igual = [c for c in comunes if all(x["sha256"] == comp[c]["sha256"] and x["variables"] == comp[c]["variables"] and x["clausulas"] == comp[c]["clausulas"] for x in propios[c])]
pide(igual == comunes, "%d fórmulas con huella en registros propios (kcert_nube.jsonl y ../k46/m_formulas.jsonl): misma SHA-256, variables y cláusulas en %d" % (len(comunes), len(igual)))
print("  nota   sin huella con la que comparar: %s" % (", ".join(c for c in F if c not in comunes) or "ninguna"))
r = os.path.join(K70, "kcert_linux.jsonl")
if EQ != "linux" and os.path.exists(r):
    o = {d["caso"]: d for d in lee(K70, "kcert_linux.jsonl") if d.get("ok")}
    print("  nota   linux solo guardó el registro de %d de las 24 (%s); certificados idénticos byte a byte a los de este equipo: %d"
          % (len(o), ", ".join(sorted(o)), sum(o[c]["cert_sha256"] == ok2[c]["cert_sha256"] for c in o if c in ok2)))
if c1 and k1: print("  coste  CaDiCaL: %.1f h en total; la más larga, %s con %.1f h. Certificados: %.2f GB; el mayor, %s con %.2f GB. Lean: %.0f min"
      % (sum(d["solver_s"] for d in c1) / 3600, max(c1, key=lambda d: d["solver_s"])["caso"], max(d["solver_s"] for d in c1) / 3600,
         sum(d["cert_B"] for d in k1.values()) / 1e9, max(k1.values(), key=lambda d: d["cert_B"])["caso"], max(d["cert_B"] for d in k1.values()) / 1e9,
         sum(d["lean_s"] for d in t2 if d.get("ok")) / 60))
print()
print("TODO COINCIDE" if not fallos else "FALLOS: %d\n- " % len(fallos) + "\n- ".join(fallos))
sys.exit(1 if fallos else 0)
