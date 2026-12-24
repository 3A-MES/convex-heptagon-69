#!/usr/bin/env python3
"""Familia G(k, h): 24 puntos rechazados del proceso voraz de Uyar.

X = 24 rechazados, e = primer extremo de seis-copas de X (existe por el lema de
truncamiento de Uyar), c = 23 - k puntos de X antes de e (el núcleo W, sin
seis-copas), h de ellos «altos» (terminan una cinco-copa en W) y k >= 0 puntos
de X después de e. No se supone nada más sobre los puntos posteriores.

Selección, en orden: W; las cinco sucesoras retenidas de max W; e; z_1..z_k;
las cinco sucesoras retenidas de z_k (de e si k = 0).

La fórmula es la F de Uyar (`contacts('F', c, h)`) con el bloque de rechazados
posteriores ampliado de 0 a k puntos. No hay ninguna cláusula nueva: las que
afectan a z_1..z_k son las que `contacts` ya genera para cualquier rechazado.
Con k = 0 la fórmula es idéntica a la de Uyar (`autocontrol`).

Nota (21-12-2026): una versión anterior decía añadir tres grupos de cláusulas
propias (N1-N3). Nunca llegaron a la fórmula, porque `contacts` reutiliza el
nombre `after` dentro de un bucle. Se han retirado del código; las fórmulas y
sus huellas SHA-256 son las mismas. El argumento `uno` se conserva sin efecto.
`rango_h` usaba c - 3 y añadía diez casos imposibles; corregido a c - 4 tras la
revisión de Codex (rama revision/g-10-1-89debcc).
"""
import hashlib, inspect, os, sys

AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, AQUI)
import r2_rejected  # noqa: E402

def _parchear():
    src = inspect.getsource(r2_rejected.contacts)
    cambios = [
        ("def contacts(task, size, count, keep, valuation=None):",
         "def contacts_g(task, size, count, keep, valuation=None, extra=0, uno=False):"),
        ("after = range(special.stop, special.stop+gap)",
         "after = range(special.stop, special.stop+gap+extra)"),
    ]
    for viejo, nuevo in cambios:
        assert src.count(viejo) == 1, viejo
        src = src.replace(viejo, nuevo)
    ns = dict(vars(r2_rejected))
    exec(compile(src, 'contacts_g(parche de r2_rejected.contacts)', 'exec'), ns)
    return ns['contacts_g']


contacts_g = _parchear()


def formula(k, h, uno=True):
    cl = []
    nv, _ = contacts_g('F', 23 - k, h, lambda i, c: cl.append(c), extra=k, uno=uno)
    return nv, cl


def escribir(k, h, ruta):
    nv, cl = formula(k, h)
    with open(ruta, 'w') as fh:
        fh.write(f'p cnf {nv} {len(cl)}\n')
        for c in cl:
            fh.write(' '.join(map(str, c)) + ' 0\n')
    return nv, len(cl), hashlib.sha256(open(ruta, 'rb').read()).hexdigest()


def autocontrol():
    """Con k = 0 y sin cláusulas nuevas, el parche reproduce la F de Uyar."""
    for size, h in ((23, 3), (22, 2)):
        a, b = [], []
        r2_rejected.contacts('F', size, h, lambda i, c: a.append(c))
        contacts_g('F', size, h, lambda i, c: b.append(c))
        assert a == b, (size, h)
    return True


def rango_h(k):
    c = 23 - k
    return range(max(1, c - 20), min(11, c - 4) + 1)  # los cuatro primeros puntos son bajos


if __name__ == '__main__':
    print('autocontrol', autocontrol())
    for k in range(1, 19):
        print(k, list(rango_h(k)))
