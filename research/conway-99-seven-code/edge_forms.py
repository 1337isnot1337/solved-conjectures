"""Check the edge form identities, including controls on 9 and 243 sites."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product

from complete import check, golay


def edge(i, j):
    return (i, j) if i < j else (j, i)


def test(a, r):
    n = len(a)
    k = r*r + r + 2
    check(a, n, k)
    neighbor = [{j for j in range(n) if row[j]} for row in a]
    edges = [(i, j) for i in range(n) for j in sorted(neighbor[i]) if i < j]
    opposite = {e: set() for e in edges}
    boundary = {e: defaultdict(int) for e in edges}
    for i, j in combinations(range(n), 2):
        if a[i][j]:
            continue
        u, v = sorted(neighbor[i] & neighbor[j])
        if i > u:
            continue
        sides = [edge(i, u), edge(u, j), edge(j, v), edge(v, i)]
        for t, e in enumerate(sides):
            opposite[e].add(sides[t-2])
            for h, f in enumerate(sides):
                boundary[e][f] += (-1)**(h-t)
    triangles = {}
    for i, j in edges:
        w, = neighbor[i] & neighbor[j]
        triangles[i, j] = [(i, j), edge(j, w), edge(i, w)]

    for e in edges:
        i, j = e
        assert len(opposite[e]) == k-2
        # y = (I - B^t B) e. Apply 3(I-P), then I - B^t B again.
        incident = {edge(x, y) for x in e for y in neighbor[x]}
        y = {f: -1 for f in incident}
        z = defaultdict(int)
        for f in incident:
            z[f] += 3*y[f]
            for g in triangles[f]:
                z[g] -= y[f]
        d = [0]*n
        for (u, v), t in z.items():
            d[u] += t
            d[v] += t
        for f in edges:
            u, v = f
            same = e == f
            meet = (i == u) + (i == v) + (j == u) + (j == v)
            across = f in opposite[e]
            assert boundary[e].get(f, 0) == (k-1)*same + across + (f in triangles[e]) - meet
            h = 2*((k-2)*same - across) + z.get(f, 0) - d[u] - d[v]
            dot = (i == u) - (i == v) - (j == u) + (j == v)
            corr = a[i][u] - a[i][v] - a[j][u] + a[j][v]
            assert h == (r*dot - corr)*((r+1)*dot + corr)
    print(n, "vertices,", len(edges)**2, "entries of each edge form verified")


def arithmetic():
    # Coefficients on the two mixed summands.
    expected = {
        3: (F(11, 51), F(110, 17), F(17, 3), F(51, 2)),
        -4: (F(3, 5), F(27, 5), F(640, 59), F(80, 3)),
    }
    for t in expected:
        p = 1 - F(4*(7+t), 3*(14+t))
        c = 7 - F(t*t, 14+t)
        m = F(87+7*t, 9)
        h = F(1178-70*t, 99)
        lower = 2 + 12*p + 2*c/m
        upper = F(53, 2) + F(3, 2)*p - 2*c/h
        assert (p, c, lower, upper) == expected[t]
    assert 29*99 % 7 == -3*1178 % 7
    print("Exact rational endpoints verified.")


if __name__ == "__main__":
    arithmetic()
    cells = list(product(range(3), repeat=2))
    test([[int((x == u) != (y == v)) for u, v in cells] for x, y in cells], 1)
    test(golay(), 4)
