"""Generate the necessary SAT clauses in the proof's indexing order.

There is no SAT search here. A missing clause is harmless for an upper
bound. Every generated clause must hold for the assignment in the report.
"""
from itertools import combinations, combinations_with_replacement, permutations


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Formula:
    """Assign a positive index to each new semantic key, in order of first use."""

    def __init__(self, keep, valuation=None):
        self.valuation = valuation
        self.symbols = {}
        self.keep = keep
        self.count = 0
        self.true = self.var('true')
        self.emit((self.true,))

    def var(self, *key):
        index = self.symbols.setdefault(key, len(self.symbols) + 1)
        if self.valuation is not None:
            self.valuation(index, key)
        return index

    def emit(self, clause):
        self.count += 1
        self.keep(self.count, clause)

    def add(self, *clause):
        if self.true not in clause:
            if -self.true in clause:
                clause = tuple(x for x in clause if x != -self.true)
            self.emit(clause)

    def equivalent_or(self, flag, literals):
        values = list(literals)
        for x in values:
            self.add(-x, flag)
        self.add(-flag, *values)

    def count_range(self, xs, lo, hi=None):
        """An exact unary prefix counter for lo <= sum(xs) <= hi."""
        hi = len(xs) if hi is None else hi
        require(0 <= lo <= hi <= len(xs), 'counter bounds')
        if lo == 0 and hi == len(xs):
            return
        if lo == len(xs) or hi == 0:
            for x in xs:
                self.add(x if lo else -x)
            return
        length = min(hi + 1, len(xs))
        previous = [self.true] + [-self.true] * length
        key = self.count, tuple(xs)
        for i, x in enumerate(xs):
            current = [self.true]
            for k in range(1, length + 1):
                y = self.var('count', key, i, k) if k <= i+1 else -self.true
                # y iff at least k earlier, or at least k-1 earlier and x
                self.add(-previous[k], y)
                self.add(-previous[k-1], -x, y)
                self.add(-y, previous[k], previous[k-1])
                self.add(-y, previous[k], x)
                current.append(y)
            previous = current
        self.add(previous[lo])
        if hi < length:
            self.add(-previous[hi+1])


def ideals(width, height):
    return sorted((t[::-1] for t in combinations_with_replacement(range(height+1), width)),
                  key=lambda t: (sum(t), t))


def linear_orders(items, order, false):
    """All extensions of forced pair orders on a small tuple."""
    if len(items) == 1:
        yield items
        return
    for i in items:
        rest = tuple(j for j in items if j != i)
        if all(order[i, j] != false for j in rest):
            for tail in linear_orders(rest, order, false):
                yield (i,) + tail


def residual_roles(f, shapes, endpoints, live, rank, out):
    """Necessary role counts in a putative 29-point residual."""
    add, var = f.add, f.var
    core = range(len(shapes))

    def both(x, y):
        if x == f.true or y == -f.true:
            return y
        if y == f.true or x == -f.true:
            return x
        z = var('both', x, y)
        add(-z, x)
        add(-z, y)
        add(-x, -y, z)
        return z

    # Penultimate vertices of six-cups whose end has some point to its right.
    flags = []
    for i, t in enumerate(shapes):
        if not (t[3] and not t[4]):
            continue
        p = var('penultimate', i)
        f.equivalent_or(p, (both(rank[1, i, j, 5], out[-1, i, j, 2]) for j in endpoints))
        flags.append(p)
    f.count_range(flags, 3)

    starts = []
    for i in core:
        p = var('start', i)
        f.equivalent_or(p, (out[1, i, j, 5] for j in core if j != i))
        if shapes[i][0] == 3:
            add(-p)
        starts.append(p)
    f.count_range(starts, 4)
    seconds = []
    for i in core:
        p = var('second', i)
        f.equivalent_or(p, (out[1, j, i, 5] for j in core if j != i))
        seconds.append(p)
    f.count_range(seconds, 4)
    for i in core:
        for j in endpoints:
            if i == j:
                continue
            for k in core:
                if k != j:
                    add(-rank[1, i, j, 5], -live[j, k], -rank[-1, i, j, 3])


def generate(task, size, keep, valuation=None):
    """B uses the core, T adds a terminal cup, D uses mixed pair ranks."""
    require(task in ('B', 'T', 'D'), 'unknown family')
    f = Formula(keep, valuation)
    add, var, yes = f.add, f.var, f.true
    mixed = task == 'D'
    cap = 5 if task == 'T' else 4
    cup = 6 if mixed else 5
    maxlen = {1: cup, -1: cap}
    shapes = ideals(cup-1, 3)
    if mixed:
        shapes = [s for s in shapes if s[-1] != 1]
    m = len(shapes)
    core = range(m)
    tail = range(m, m + (cup-1 if task == 'T' else 0))
    owners = range(tail.stop)
    active = [var('occupied', i) if i < m else yes for i in owners]
    add(active[0])
    if not mixed:
        add(active[1])
        add(active[2], active[3])
    f.count_range(active[:m], size, size)
    if mixed:
        endpoints = [i for i in core if shapes[i][4]]
        eflags = [active[i] for i in endpoints]
        f.count_range(eflags, 4)

    # key = directed pair. A live edge needs both owners and their true order.
    order, live, allowed = {}, {}, {}
    rectangle = (cap - 1,) * (cup-1)
    for i, j in combinations(owners, 2):
        forced = j >= m or all(a <= b for a, b in zip(shapes[i], shapes[j]))
        before = yes if forced else var('before', i, j)
        order[i, j], order[j, i] = before, -before
        for a, b in ((i, j), (j, i)):
            o = order[a, b]
            if o == -yes:
                live[a, b], allowed[a, b] = -yes, []
                continue
            g = live[a, b] = var('live', a, b)
            add(-g, active[a])
            add(-g, active[b])
            add(-g, o)
            add(-active[a], -active[b], -o, g)
            low = shapes[a] if a < m else ()
            high = shapes[b] if b < m else rectangle
            cells = [(x+1, y) for x in range(len(high))
                     for y in range(1, high[x]+1) if x >= len(low) or y > low[x]]
            if mixed:
                cells = [p for p in cells if p != (5, 1)]
            allowed[a, b] = cells
            if not cells:
                add(-g)

    sign, triples = {}, []
    for group in combinations(owners, 3):
        value = var('chronological cup', *group)
        for i, j, k in permutations(group):
            sign[i, j, k] = value
            if live[i, j] != -yes and live[j, k] != -yes:
                add(-live[i, j], -live[j, k], live[i, k])
                if live[i, k] != -yes:
                    triples.append((i, j, k))

    if tail:
        for t in combinations(tail, 3):
            add(sign[t])
        for i in core:
            last = var('last', i)
            add(-last, active[i])
            for j in core:
                if i != j:
                    add(-last, -live[i, j])
            for j, k in combinations(tail, 2):
                add(-last, sign[i, j, k])
        add(*(var('last', i) for i in core))

    # In D, inc[-1,i,j,r] uses 4 - outgoing cap rank instead
    # of incoming cap rank. The cup coordinate stays unchanged.
    inc, out, support = {}, {}, {}
    for (i, j), g in live.items():
        cells = allowed[i, j]
        for c, limit in maxlen.items():
            values = {z[0 if c == 1 else 1] for z in cells}
            inc[c, i, j, limit] = -yes
            for r in range(limit-1, 0, -1):
                higher = inc[c, i, j, r+1]
                # Threshold predicates are false off the edge. Collapse
                # equivalent thresholds using the allowed coordinate set.
                if not values or r > max(values):
                    threshold = -yes
                elif r <= min(values):
                    threshold = g
                elif r not in values:
                    threshold = higher
                else:
                    threshold = var('incoming', c, i, j, r)
                inc[c, i, j, r] = threshold
                if higher != threshold:
                    add(-higher, threshold)
        labels = []
        for x, y in cells:
            label = var('label', i, j, x, y)
            labels.append(label)
            add(-label, inc[1, i, j, x])
            add(-label, inc[-1, i, j, y])
            add(-label, -inc[1, i, j, x+1])
            add(-label, -inc[-1, i, j, y+1])
            support.setdefault((j, x, y), []).append(label)
        if g != -yes:
            add(-g, *labels)
    for j, shape in enumerate(shapes):
        for x, y in enumerate(shape, 1):
            if y > (shape[x] if x < len(shape) else 0):
                add(-active[j], *support.get((j, x, y), ()))

    for c, limit in maxlen.items():
        for (i, j), g in live.items():
            out[c, i, j, 1] = g
            for r in range(2, limit+1):
                z = -yes if r == limit or g == -yes else var('outgoing', c, i, j, r)
                out[c, i, j, r] = z
                add(-z, out[c, i, j, r-1])
                add(-z, -inc[c, i, j, limit+1-r])

                if mixed and c == -1:
                    add(-g, z, inc[c, i, j, limit+1-r])
    if mixed:
        for i, j in live:
            if shapes[i][3]:
                add(-out[-1, i, j, 3])
            if shapes[i][4]:
                add(-out[-1, i, j, 2])
            if i == 0:
                for r in range(2, cap):
                    add(-inc[1, i, j, r])

    witnesses = {}
    for i, j, k in triples:
        for c, limit in maxlen.items():
            turn = c * sign[i, j, k]
            for r in range(1, limit):
                u, v = inc[c, i, j, r], inc[c, j, k, r+1]
                later, earlier = out[c, j, k, r], out[c, i, j, r+1]
                add(-u, -live[j, k], -turn, v)
                add(-later, -live[i, j], -turn, earlier)
                if r >= 2 and mixed:
                    if c == 1:
                        add(-u, -live[j, k], -turn, inc[c, i, k, r])
                        add(-inc[c, i, k, r], -live[j, k], -live[i, j], turn, u)
                    else:
                        add(-inc[c, i, k, r], -live[i, j], -live[j, k],
                            -turn, inc[c, j, k, r])
                        add(-inc[c, j, k, r], -live[i, j], turn, inc[c, i, k, r])
                elif r >= 2:
                    # At i, increasing the slope increases the cup rank
                    # weakly and decreases the cap rank weakly.
                    add(-u, -live[j, k], -turn, inc[c, i, k, r])
                    if r < maxlen[-c]:
                        add(-inc[-c, i, k, r], -live[i, j], -live[j, k],
                            -turn, inc[-c, i, j, r])
                if (not mixed or c == 1) and k < m and r < limit-1 and v != -yes and u != -yes:
                    w = var('predecessor', c, i, j, k, r)
                    witnesses.setdefault(('in', c, j, k, r+1), []).append(w)
                    add(-w, u)
                    add(-w, turn)
                    add(-w, live[j, k])
                if ((task == 'B' or (mixed and c == -1)) and r < limit-1
                        and earlier != -yes and later != -yes):
                    w = var('successor', c, i, j, k, r)
                    witnesses.setdefault(('out', c, i, j, r+1), []).append(w)
                    add(-w, later)
                    add(-w, turn)
                    add(-w, live[i, j])
    for c, limit in maxlen.items():
        for i, j in permutations(core, 2):
            for r in range(2, limit):
                if not mixed or c == 1:
                    add(-inc[c, i, j, r], *witnesses.get(('in', c, i, j, r), ()))
                if task == 'B' or (mixed and c == -1):
                    add(-out[c, i, j, r], *witnesses.get(('out', c, i, j, r), ()))

    if mixed:
        residual_roles(f, shapes, endpoints, live, inc, out)
    four, ends, five, six = {}, {}, {}, {}
    for i, j, k in triples:
        for c in (1, -1):
            z = four[c, i, j, k] = var('four', c, i, j, k)
            add(-z, live[i, j])
            add(-z, inc[c, j, k, 3])
            add(-z, c * sign[i, j, k])
            ends[c, i, k] = var('ends', c, i, k)
            add(-z, ends[c, i, k])
            if mixed and c == 1 and shapes[k][3]:
                q = five[i, j, k] = var('five', i, j, k)
                add(-q, inc[1, j, k, 4])
                add(-q, live[i, j])
                if shapes[k][4]:
                    h = six[i, k] = var('six', i, k)
                    add(-h, live[i, k])
                    add(-h, -live[i, j], -live[j, k], sign[i, j, k])

    for group in combinations(owners, 4):
        for i, j, k, l in linear_orders(group, order, -yes):
            packet = sign[i, j, k], sign[i, j, l], sign[i, k, l], sign[j, k, l]
            a, b, d = -live[i, j], -live[j, k], -live[k, l]
            for x, y, z in combinations(packet, 3):
                add(a, b, d, -x, y, -z)
                add(a, b, d, x, -y, z)
            for c in (1, -1):
                if inc[c, j, k, 2] != -yes and inc[c, k, l, 3] != -yes:
                    add(a, b, d, -c*packet[0], -c*packet[3], four[c, i, k, l])
                if maxlen[c] >= 5 and inc[c, j, k, 3] != -yes and inc[c, k, l, 4] != -yes:
                    add(-four[c, i, j, k], d, -c*packet[3], -ends[-c, i, l])
                    if mixed and c == 1 and shapes[l][3]:
                        add(-four[1, i, j, k], d, -packet[3], five[i, k, l])
                        if shapes[k][3] and shapes[l][4]:
                            add(-five[i, j, k], d, -packet[3], six[i, l])
    return len(f.symbols), f.count
