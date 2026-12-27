# Finite check of Theorem 1 in exposed-faces.md on an m x m grid, over all convex
# lattice sets (including the empty set and single points), of the converse
# identities, and of the height-3 example in Section 4.
# Usage: python3 check_thm1.py m
import itertools
import sys
import time
from collections import Counter, defaultdict
from math import gcd


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def chain(points):
    h = []
    for p in points:
        while len(h) > 1 and cross(h[-2], h[-1], p) <= 0:
            h = h[:-1]
        h.append(p)
    return h[:-1]


def hull(points):
    p = sorted(points)
    return p if len(p) < 3 else chain(p) + chain(p[::-1])


def lattice_hull(points):
    h = hull(points)
    if len(h) < 2:
        return frozenset(h)
    xs = range(min(p[0] for p in h), max(p[0] for p in h) + 1)
    ys = range(min(p[1] for p in h), max(p[1] for p in h) + 1)
    edges = list(zip(h, h[1:] + h[:1]))
    return frozenset(q for q in itertools.product(xs, ys)
                     if all(cross(a, b, q) >= 0 for a, b in edges))


def convex_sets(m):
    full = frozenset(itertools.product(range(m), repeat=2))
    seen, layer = {full}, [full]
    while layer:
        nxt = []
        for k in layer:
            for v in hull(k):
                j = k - {v}
                if j not in seen:
                    seen.add(j)
                    nxt.append(j)
        layer = nxt
    return seen


def odd_counts(k):
    c = Counter()
    for a, b in itertools.combinations(sorted(k), 2):
        s = (a[0] + b[0], a[1] + b[1])
        if s[0] % 2 or s[1] % 2:
            c[s] += 1
    return frozenset(c.items())


def product(gs, sign):
    p = {(0, 0): 1}
    for g in gs:
        q = Counter(p)
        for a, x in p.items():
            q[(a[0] + g[0], a[1] + g[1])] += sign * x
        p = q
    return {a: x for a, x in p.items() if x}


def normal(p):
    k = min(p)
    return {(a[0] - k[0], a[1] - k[1]): x for a, x in p.items()}


def up_to_sign(gs):
    return {max(g, (-g[0], -g[1])) for g in gs}


def matches(x, y):
    """N if (x, y) is a pair of Theorem 1, else None. The vectors g_i are the edges of conv(x u y)."""
    h = hull(x | y)
    edges = [(b[0] - a[0], b[1] - a[1]) for a, b in zip(h, h[1:] + h[:1])]
    n = len(edges) // 2
    gs = edges[:n]
    total = normal(Counter(x) + Counter(y))
    diff = normal({p: (p in x) - (p in y) for p in x ^ y})
    minus = normal(product(gs, -1))
    if total != normal(product(gs, 1)) or diff not in (minus, {a: -c for a, c in minus.items()}):
        return None
    if n == 2:
        return 2
    signed = [(s * g[0], s * g[1]) for g in gs for s in (1, -1)]
    for e, f in itertools.permutations(signed, 2):
        if abs(e[0] * f[1] - e[1] * f[0]) == 1:
            want = [e, f, (f[0] - e[0], f[1] - e[1])]
            if n == 4:
                want.append((f[0] + e[0], f[1] + e[1]))
            if len(want) == n and up_to_sign(want) == up_to_sign(gs):
                return n
    return None


m = int(sys.argv[1])
t0 = time.time()
sets = convex_sets(m)
assert all(lattice_hull(k) == k for k in itertools.islice(sets, 0, None, 50))
groups = defaultdict(list)
for k in sets:
    groups[odd_counts(k)].append(k)
found, bad = Counter(), 0
for g in groups.values():
    for x, y in itertools.combinations(g, 2):
        if len(hull(x | y)) < 3:
            continue
        n = matches(x, y)
        if n is None:
            bad += 1
            print("VIOLATION", sorted(x), sorted(y))
        else:
            found[n] += 1
            assert len(x) == len(y) == 2 ** (n - 1)
print("grid", m, "convex sets", len(sets), "pairs by N", dict(sorted(found.items())),
      "violations", bad, "seconds", round(time.time() - t0, 1))

for gs in ([(1, 0), (0, 1), (-1, 1)], [(1, 0), (0, 1), (1, 1), (-1, 1)]):
    s, d = product(gs, 1), product(gs, -1)
    x = frozenset(p for p in s if s[p] + d.get(p, 0) == 2)
    y = frozenset(p for p in s if s[p] - d.get(p, 0) == 2)
    assert all(s[p] == (p in x) + (p in y) for p in s)
    assert lattice_hull(x) == x and lattice_hull(y) == y and odd_counts(x) == odd_counts(y)
    print("converse N", len(gs), "sizes", len(x), len(y), "common", len(x & y))


def primitive_counts(k):
    c = Counter()
    for a, b in itertools.product(k, repeat=2):
        u = (a[0] + b[0], a[1] + b[1] + 2)
        if gcd(u[0], u[1], 6) == 1:
            c[u] += 1
    return c


x = [(0, 0), (1, 0), (2, 0), (0, 1)]
y = [(0, 0), (1, 0), (2, 0), (1, 1)]
print("height-3 example has equal primitive counts:", primitive_counts(x) == primitive_counts(y))
