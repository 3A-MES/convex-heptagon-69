"""Generate necessary conditions for contacts between rejected and retained points.
The number of cup endpoints in the ordinary core determines the case.
"""
from itertools import combinations, permutations
from r2_sources import Formula, ideals, linear_orders, require


def high_points(count, ends, slopes, keep, valuation=None, gap=0):
    """Fixed order. Four witnesses, high points, five retained, ends, five retained."""
    f = Formula(keep, valuation)
    var, add, true = f.var, f.add, f.true
    high = range(4, count+4)
    left = range(count+4, count+9)
    special = range(left.stop, left.stop+ends)
    after = range(special.stop, special.stop+gap)
    right = range(after.stop, after.stop+5)
    names = range(right.stop)
    core = range(high.stop)
    block = [*special, *after]
    rejected = [*core, *block]
    signs = {t: var('turn', *t) for t in combinations(names, 3)}
    require(ends+gap in (1, 3) and ends == 1+gap, 'high family')
    chains = [range(5), [high[-1], *left], [block[-1], *right]]
    for seq in chains:
        for triple in combinations(seq, 3):
            add(signs[triple])

    if gap:
        add(signs[tuple(block)])
    inc, out = {}, {}
    for i, j in combinations(names, 2):
        for c, limit in ((1, 6), (-1, 5)):
            for ranks, key in ((inc, 'incoming'), (out, 'outgoing')):
                ranks[c, i, j, 1] = true
                for r in range(2, limit+1):
                    x = ranks[c, i, j, r] = -true if r == limit else var(key, c, i, j, r)
                    add(-x, ranks[c, i, j, r-1])
            for r in range(2, limit):
                add(-inc[c, i, j, r], -out[c, i, j, limit+1-r])
        if j in core:
            add(-inc[1, i, j, 5])
        if j in rejected:
            add(-inc[-1, i, j, 4])
            add(out[-1, i, j, 2])
        if i in special:
            add(-out[-1, i, j, 3])
            add(inc[-1, i, j, 2])
        if i in high and j in core:
            add(inc[-1, i, j, 2])
        if i in high and j in rejected:
            add(-out[-1, i, j, 4])
    for i, j, k in combinations(names, 3):
        turn = signs[i, j, k]
        for c, limit in ((1, 6), (-1, 5)):
            for r in range(1, limit):
                add(-c*turn, -inc[c, i, j, r], inc[c, j, k, r+1])
                add(-c*turn, -out[c, j, k, r], out[c, i, j, r+1])
                if slopes and r >= 2:
                    add(-c*turn, -inc[c, i, j, r], inc[c, i, k, r])
                    add(c*turn, -inc[c, i, k, r], inc[c, i, j, r])
                    add(-c*turn, -out[c, j, k, r], out[c, i, k, r])
                    add(c*turn, -out[c, i, k, r], out[c, j, k, r])
        add(-var('six', i, k), turn)
    for group in combinations(names, 4):
        i, j, k, l = group
        packet = [signs[t] for t in combinations(group, 3)]
        for a, b, d in combinations(packet, 3):
            add(-a, b, -d)
            add(a, -b, d)
        u, x = packet[0], packet[3]
        for c in (1, -1):
            add(-c*u, -c*x, var('ends', c, i, l))
            add(-c*u, -c*x, var('four', c, i, k, l))
            add(-var('four', c, i, j, k), -c*x, -var('ends', -c, i, l))
        add(-var('four', 1, i, j, k), -x, var('five', i, k, l))
        add(-var('five', i, j, k), -x, var('six', i, l))
    return len(f.symbols), f.count


def both(f, x, y):
    if x == f.true or y == -f.true:
        return y
    if y == f.true or x == -f.true:
        return x
    z = f.var('both', x, y)
    f.add(-z, x)
    f.add(-z, y)
    f.add(-x, -y, z)
    return z


def contacts(task, size, count, keep, valuation=None):
    """F has one special endpoint, J has two and one more rejected point."""
    require(task in ('F', 'J'), 'contacts family')
    triple = task == 'J'
    gap = int(triple)
    f = Formula(keep, valuation)
    var, add, true = f.var, f.add, f.true
    shapes = [(*s, 0) for s in ideals(3, 3)]
    low = range(len(shapes))
    high = range(low.stop, low.stop+count)
    shapes += [(3, 3, 3, 3)]*count  # Domain bound, not a prescribed shape.
    core = range(high.stop)
    left = range(core.stop, core.stop+5)
    special = range(left.stop, left.stop+(2 if triple else 1))
    after = range(special.stop, special.stop+gap)
    right = range(after.stop, after.stop+5)
    a = special[0]
    names = range(right.stop)
    block = [*special, *after]
    rejected = [*core, *block]
    kept = [*left, *right]
    present = [var('occupied', i) if i in low else true for i in names]
    add(present[0])
    add(present[1])
    add(present[2], present[3])
    f.count_range(present[:low.stop], size-count, size-count)

    def extent(i, c):
        if i in special:
            return 5 if c == 1 else 3
        if i not in core:
            return 5 if c == 1 else 4
        return sum(h > 0 for h in shapes[i]) if c == 1 else shapes[i][0]

    def domain(i, j):
        dest = shapes[j] if j in core else (3,)*5 if j in special else (4,)*5
        for x, height in enumerate(dest, 1):
            for y in range(1, height+1):
                if i in high and j in core and y == 1:
                    continue
                if i in low:
                    if x <= 4 and y <= shapes[i][x-1]:
                        continue
                    if x > extent(i, 1)+1 or y > extent(i, -1)+1:
                        continue
                if i in special and y == 1:
                    continue
                if i in left and j in left and not i-left.start+2 <= x <= j-left.start+1:
                    continue
                if i in right and j in right and not i-right.start+2 <= x <= j-right.start+1:
                    continue
                if i == block[-1] and x > j-right.start+1:
                    continue
                yield x, y

    live, order, allowed = {}, {}, {}
    for i, j in combinations(names, 2):
        fixed = (j not in core or
                 (j in low and all(x <= y for x, y in zip(shapes[i], shapes[j]))) or
                 (j in high and (i in high or extent(i, -1) <= 1)))
        o = true if fixed else var('before', i, j)
        order[i, j], order[j, i] = o, -o
        for u, v, earlier in ((i, j, o), (j, i, -o)):
            if earlier == -true:
                live[u, v], allowed[u, v] = -true, []
                continue
            g = live[u, v] = var('live', u, v)
            add(-g, present[u])
            add(-g, present[v])
            add(-g, earlier)
            add(-present[u], -present[v], -earlier, g)
            allowed[u, v] = list(domain(u, v))
            if not allowed[u, v]:
                add(-g)

    sign, triples = {}, []
    for group in combinations(names, 3):
        z = var('turn', *group)
        for i, j, k in permutations(group):
            sign[i, j, k] = z
            if live[i, j] == -true or live[j, k] == -true:
                continue
            add(-live[i, j], -live[j, k], live[i, k])
            if live[i, k] != -true:
                triples.append((i, j, k))
    for group in combinations(left, 3):
        add(sign[group])
    for group in combinations([block[-1], *right], 3):
        add(sign[group])
    if triple:
        add(sign[tuple(block)])
    for i in core:
        z = var('last', i)
        add(-z, present[i])
        for j in core:
            if i != j:
                add(-z, -live[i, j])
        for j, k in combinations(left, 2):
            add(-z, sign[i, j, k])
        for j in [*block[1:], *right]:
            add(-z, -sign[i, a, j])
    add(*(var('last', i) for i in core))
    for group in combinations(kept, 6):
        add(*(-sign[group[t:t+3]] for t in range(4)))

    inc, corners = {}, {}
    for (i, j), g in live.items():
        labels = allowed[i, j]
        for c, limit in ((1, 6), (-1, 5)):
            possible = {z[0 if c == 1 else 1] for z in labels}
            inc[c, i, j, limit] = -true
            for r in reversed(range(1, limit)):
                higher = inc[c, i, j, r+1]
                x = (-true if not possible or max(possible) < r else g if min(possible) >= r
                     else higher if r not in possible else var('incoming', c, i, j, r))
                inc[c, i, j, r] = x
                if x != higher:
                    add(-higher, x)
        if g == -true or not labels:
            continue
        for x in sorted({z[0] for z in labels}):
            ys = [y for first, y in labels if first == x]
            add(-inc[1, i, j, x], inc[1, i, j, x+1], inc[-1, i, j, min(ys)])
            add(-inc[1, i, j, x], inc[1, i, j, x+1], -inc[-1, i, j, max(ys)+1])
        if j in low:
            for x, y in enumerate(shapes[j][:3], 1):
                if y > shapes[j][x] and (x, y) in labels:
                    z = both(f, inc[1, i, j, x], inc[-1, i, j, y])
                    corners.setdefault((j, x, y), []).append(z)
    for i in high:
        add(*(inc[1, j, i, 4] for j in core if i != j))
    for i in low:
        for x, y in enumerate(shapes[i][:3], 1):
            if y > shapes[i][x]:
                add(-present[i], *corners.get((i, x, y), ()))
    for i in special:
        add(*(inc[1, j, i, 5] for j in rejected if j != i))
    for i in core:
        for r, j in enumerate(left, 2):
            add(-var('last', i), -inc[1, i, j, r])

    # Outgoing cap lengths include a possible final step from a rejected point.
    out = {}
    for i, j in live:
        out[i, j, 1] = live[i, j]
        limit = 2 if i in special else 3 if i in high and j in rejected else 4
        for r in range(2, 6):
            if r > limit or live[i, j] == -true or j+r > len(names):
                x = -true
            elif j in rejected and r == 2:
                x = live[i, j]
            else:
                x = var('extended', i, j, r)
            out[i, j, r] = x
            add(-x, out[i, j, r-1])
            add(-x, -inc[-1, i, j, 6-r])

    for j in names:
        for c, limit in ((1, 6), (-1, 5)):
            for r in range(1, min(limit-2, extent(j, c))+1):
                after = [k for k in names if j != k and inc[c, j, k, r+1] != -true]
                if not after:
                    continue
                choices = []
                for i in core if j in core else names:
                    if i == j or inc[c, i, j, r] == -true:
                        continue
                    pivot = var('pivot', c, j, r, i)
                    choices.append(pivot)
                    add(-pivot, inc[c, i, j, r])
                    for k in after:
                        if k != i and live[i, k] != -true:
                            add(-pivot, -inc[c, j, k, r+1], c*sign[i, j, k])
                if j in low or ((j in special or j in high) and c == 1):
                    add(-present[j], *choices)
                else:
                    for k in after:
                        add(-inc[c, j, k, r+1], *choices)
        for r in range(1, 4):
            before = [i for i in names if i != j and out[i, j, r+1] != -true
                      and (r >= 2 or j not in rejected)]
            if not before:
                continue
            choices = []
            for k in names:
                if j == k or out[j, k, r] == -true:
                    continue
                pivot = var('down', j, r, k)
                choices.append(pivot)
                add(-pivot, out[j, k, r])
                for i in before:
                    if k != i and live[i, k] != -true:
                        add(-pivot, -out[i, j, r+1], -sign[i, j, k])
            for i in before:
                add(-out[i, j, r+1], *choices)

    for i, j, k in triples:
        for c, limit in ((1, 6), (-1, 5)):
            s = c*sign[i, j, k]
            for r in range(1, limit):
                x = inc[c, i, j, r]
                add(-x, -live[j, k], -s, inc[c, j, k, r+1])
                if r >= 2:
                    add(-x, -live[j, k], -s, inc[c, i, k, r])
                    add(-inc[c, i, k, r], -live[i, j], -live[j, k], s, x)
        for r in range(1, 5):
            add(-out[j, k, r], -live[i, j], sign[i, j, k], out[i, j, r+1])
        if j in special and (triple or i in core):
            if triple:
                add(-inc[1, i, j, 5], -live[j, k], -sign[i, j, k])
            else:
                add(-inc[1, i, j, 5], -sign[i, j, k])
            if triple and j == a+1 and i in core:
                add(-inc[1, i, j, 5], inc[1, i, a, 5])
        if triple and i in special and k in block:
            add(-inc[1, i, j, 4], -sign[i, j, k])
    if triple:
        add(*(inc[1, i, a+1, 5] for i in core))
        spanning(f, core, low, high, special, left, shapes, live, sign, inc, present)
    if count == size-20:
        for i in low:
            add(-var('last', i))
    if triple:
        for i, j in combinations(high, 2):
            add(-inc[1, i, j, 4], -sign[i, j, a], inc[1, j, a, 5])
        for i, j in combinations(high, 2):
            for l in special[:2]:
                add(-inc[1, j, l, 5], sign[i, j, l])

    reach, four, five, six = {}, {}, {}, {}
    for i, j, k in triples:
        for c in (1, -1):
            if inc[c, j, k, 3] == -true or extent(j, c) < 2:
                continue
            u = four[c, i, j, k] = var('four', c, i, j, k)
            add(-u, live[i, j])
            add(-u, inc[c, j, k, 3])
            add(-u, c*sign[i, j, k])
            y = reach[c, i, k] = var('ends', c, i, k)
            add(-u, y)
        if inc[1, j, k, 4] != -true:
            u = five[i, j, k] = var('five', i, j, k)
            add(-u, live[i, j])
            add(-u, inc[1, j, k, 4])
            add(-u, sign[i, j, k])
        if k not in core:
            v = six[i, k] = var('six', i, k)
            add(-v, live[i, k])
            add(-v, -live[i, j], -live[j, k], sign[i, j, k])
    for group in combinations(names, 4):
        for i, j, k, l in linear_orders(group, order, -true):
            g, h, d = -live[i, j], -live[j, k], -live[k, l]
            u, v, w, x = sign[i, j, k], sign[i, j, l], sign[i, k, l], sign[j, k, l]
            for s, t, z in ((u, v, x), (v, w, x)):
                add(g, h, d, -s, t, -z)
                add(g, h, d, s, -t, z)
            for c in (1, -1):
                if (c, i, k, l) in four and inc[c, j, k, 2] != -true:
                    add(g, h, d, -c*u, -c*x, four[c, i, k, l])
                if (inc[c, k, l, 4] != -true and (c, i, j, k) in four
                        and (-c, i, l) in reach):
                    add(-four[c, i, j, k], d, -c*x, -reach[-c, i, l])
            if (i, k, l) in five and (1, i, j, k) in four:
                add(-four[1, i, j, k], d, -x, five[i, k, l])
            if (i, j, k) in five and (i, l) in six and inc[1, k, l, 5] != -true:
                add(-five[i, j, k], d, -x, six[i, l])
    return len(f.symbols), f.count


def spanning(f, core, low, high, special, left, shapes, live, sign, inc, present):
    var, add = f.var, f.add
    a, b = special[:2]
    starts = []
    for i in core:
        z = var('span', i)
        starts.append(z)
        add(-z, present[i])
        add(-z, sign[i, a, b])
        add(-z, -inc[1, i, a, 3])
        if i in low and shapes[i][0] == 3:
            add(-z)
        if i in high:
            for j in core:
                if i != j:
                    add(-z, -inc[-1, j, i, 3])
        for j in core:
            if i != j:
                add(-z, -live[j, i], -inc[1, j, i, 2], -sign[j, i, a])
                add(-z, -live[i, j], sign[i, j, b])
        for j in left:
            add(-z, sign[i, j, b])
    add(*starts)
