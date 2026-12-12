"""Finite checks for the compatible-split argument. Python 3.12, standard library."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, lcm, prod


def relations(n):
    """Enumerate exact sums on two through five distinct right-hand denominators."""
    scale = lcm(*range(1, n + 1))
    parts = {scale // a: a for a in range(1, n + 1)}
    for length in range(2, 6):
        for right in combinations(parts, length):
            head = parts.get(sum(right))
            if head:
                yield (head, *(parts[x] for x in right))


def check_tuple(ns, cutoff):
    g = gcd(*ns)
    reduced = [n // g for n in ns]
    leaves = frozenset(range(len(ns)))
    factors = Counter()
    b = reduced[:]
    for p in range(cutoff + 1, max(ns) + 1):
        if any(p % k == 0 for k in range(2, p)):
            continue
        if any(n % (p * p) == 0 for n in reduced):
            return "power"
        mark = frozenset(i for i in leaves if reduced[i] % p == 0)
        if mark:
            assert 2 <= len(mark) < len(ns)
            for i in mark:
                b[i] //= p
            factors[mark] = factors.get(mark, 1) * p
    clusters = {leaves - a if 0 in a else a for a in factors}
    if any(a & d and a - d and d - a for a, d in combinations(clusters, 2)):
        return "crossing"

    # A vertex is described by the three leaf sets in its directions.
    vertices = []

    def refine(s):
        if len(s) == 1:
            return
        inside = [a for a in clusters if a < s]
        a = max(inside, key=len) if inside else frozenset([min(s)])
        vertices.append((leaves - s, a, s - a))
        refine(a)
        refine(s - a)

    refine(leaves - {0})
    assert len(vertices) == len(ns) - 2
    y = [lcm(*ns) // n for n in ns]
    y[0] *= -1
    c = [lcm(*b) // m for m in b]
    internal = {a: x for a, x in factors.items() if len(a) < len(ns) - 1}
    flow = {}
    for vertex in vertices:
        away = prod(x for a, x in internal.items() if any(a <= d for d in vertex))
        for d in vertex:
            value, rem = divmod(abs(sum(y[i] for i in d)), away)
            assert rem == 0 and value > 0 and d not in flow
            flow[d] = value
        up, left, right = vertex
        assert flow[up] == flow[left] + flow[right]
        assert min(flow[d] for d in vertex) * away * max(ns) >= -y[0] * min(ns)
        assert (flow[up] * away < -y[0]) == (len(up) > 1)
    h = {}
    for d, value in flow.items():
        if len(d) == 1:
            i, = d
            assert value == c[i] * factors.get(leaves - d, 1)
            h[d] = 1
        else:
            h[d] = gcd(value, flow[leaves - d])
            assert value == h[d] * internal.get(leaves - d, 1)
    for i, n in enumerate(ns):
        num = g * b[i] * prod(value // h[d] for d, value in flow.items() if i not in d)
        assert n * prod(c[j] for j in leaves - {i}) == num
    return "tree"


def shapes(limit):
    """Unlabelled internal trees of maximum degree three, by adding leaves."""
    layer = [((),)]
    for _ in range(limit):
        yield from layer
        new = {}
        for tree in layer:
            for v in range(len(tree)):
                if len(tree[v]) == 3:
                    continue
                t = list(tree) + [(v,)]
                t[v] += (len(tree),)

                def root(u, parent):
                    return tuple(sorted(root(w, u) for w in t[u] if w != parent))

                key = min(root(u, -1) for u in range(len(t)))
                new[key] = tuple(t)
        layer = new.values()


def check_exponents():
    # Enclose exp(-1/2) by the alternating series.
    high = sum(Fraction((-1)**j, 2**j * factorial(j)) for j in range(11))
    low = high - Fraction(1, 2**10 * factorial(10))
    assert 4 * (Fraction(1, 2) - high**2 - 2 * high**5) + low**2 > Fraction(23, 100)
    assert Fraction(1, 2) - high**2 - 2 * high**6 > 0
    tested = 0
    minimum = 1
    for tree in shapes(8):
        def component(v, parent):
            return {v}.union(*(component(w, v) for w in tree[v] if w != parent))

        dirs = [[component(w, v) for w in tree[v]] + [set()] * (3 - len(tree[v]))
                for v in range(len(tree))]
        for mask in range(1, 1 << len(tree)):
            active = {v for v in range(len(tree)) if mask >> v & 1}
            reps = {v: sum(not (d & active) for d in dirs[v]) for v in active}
            m = sum(reps.values())
            edges = sum(w in active for v in active for w in tree[v]) // 2
            powers = []
            for v in active:
                for d in dirs[v]:
                    k = sum(reps[w] for w in d & active) or 1
                    powers.append(m - k)
            gain = 1 - high**m if len(active) < 3 else low**2
            margin = sum(1 - high**k for k in powers) - len(active) - edges - Fraction(m, 2) + gain
            assert margin > Fraction(1, 200)
            minimum = min(minimum, margin)
            tested += 1
    print("Tree and active-set cases:", tested, "margin exceeds", int(minimum * 100000) / 100000)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    counts = Counter()
    example = None
    for ns in relations(48):
        for cutoff in (1, 3, 7):
            state = check_tuple(ns, cutoff)
            counts[state] += 1
            if state == "crossing" and len(ns) == 4 and not example:
                example = (ns, cutoff)
    assert counts["tree"] and example
    print("Relation and cutoff pairs:", dict(counts), "crossing example:", example)
    check_exponents()
