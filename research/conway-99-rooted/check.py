#!/usr/bin/env python3
"""Integer checks for the two fixed operators and the 243-point control."""
from itertools import combinations, product
from math import gcd
from operator import mul


def projector(a, scale, rank):
    """Rows are those of scale times an orthogonal projector."""
    assert a == list(map(list, zip(*a)))
    assert sum(row[i] for i, row in enumerate(a)) == rank * scale
    for i, row in enumerate(a):
        for j in range(i + 1):
            assert sum(map(mul, row, a[j])) == scale * row[j]


def fixed(r):
    """Return the two numerators F_t times t^2-1."""
    k = r * (r + 1) + 2
    labels = [e for e in combinations(range(k), 2) if e[0] ^ 1 != e[1]]
    stars = [[i for i, e in enumerate(labels) if x in e] for x in range(k)]
    s = -r - 1

    def numerator(t):
        a = []
        for e in labels:
            mates = {x ^ 1 for x in e}
            row = [(t**2 - 1)*t*(e == f) + 2 - t*len(set(e) & set(f))
                   - len(mates & set(f)) for f in labels]
            assert sum(row) == (t**2 - 1)*(k - 2)
            for x, star in enumerate(stars):
                expected = 2 - (x in e) - (x in mates)
                assert sum(row[j] for j in star) == (t**2 - 1)*expected
            a.append(row)
        return a

    u, v = numerator(r), numerator(s)
    a, b = r*r - 1, s*s - 1
    diff = [[b*x - a*y for x, y in zip(row, col)] for row, col in zip(u, v)]
    projector(diff, a*b*(r-s), len(labels) - k)
    print("k", k, "outer", len(labels), "kernel", len(labels) - k,
          "denominators", a, b, "gcd", gcd(a, b))
    return labels, u, v


def ternary_graph():
    """The 243-vertex example, following the archived triangle_ball.py."""
    for coeff in product(range(3), repeat=5):
        if not coeff[0]:
            continue
        start = x = (1, 0, 0, 0, 0)
        steps = []
        for _ in range(11):
            steps.extend([x, tuple(-v % 3 for v in x)])
            x = tuple((v - x[-1]*c) % 3 for v, c in zip((0,) + x[:-1], coeff))
        if x == start and len(set(steps)) == 22:
            break
    else:
        raise AssertionError("missing degree-five polynomial")

    def neighbors(x):
        return {tuple((a+b) % 3 for a, b in zip(x, y)) for y in steps}

    adj = {x: neighbors(x) for x in product(range(3), repeat=5)}
    assert all(x not in row and all(x in adj[y] for y in row) for x, row in adj.items())
    for x, y in combinations(adj, 2):
        assert len(adj[x] & adj[y]) == 2 - (y in adj[x])
    return steps, adj


def control():
    steps, adj = ternary_graph()
    edges, u, v = fixed(4)
    zero = (0,)*5
    outer = []
    for i, j in edges:
        y, = adj[steps[i]].intersection(adj[steps[j]]) - {zero}
        outer.append(y)
    assert len(set(outer)) == 220
    b = [[int(y in adj[x]) for y in outer] for x in outer]
    minus = [[x - 15*y for x, y in zip(i, j)] for i, j in zip(u, b)]
    plus = [[24*y - x for x, y in zip(i, j)] for i, j in zip(v, b)]
    projector(minus, 15*9, 88)
    projector(plus, 24*9, 110)
    print("243-vertex control, outer ranks 88 and 110")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    fixed(3)
    control()
