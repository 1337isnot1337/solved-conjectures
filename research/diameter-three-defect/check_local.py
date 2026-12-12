"""Exact local Moore-defect checks. Run python3 -B check_local.py."""
from itertools import combinations, permutations
from math import lcm
from fractions import Fraction

from check import walks


def shift(x, y, p, q):
    assert p[0] == q[0] == x and p[-1] == q[-1] == y
    assert not set(p[1:-1]).intersection(q[1:-1])
    a, c = p[1], q[-2]
    return a, c, (a,) + q[:-1], p[1:] + (c,)


def check_graph(name, g):
    n = len(g)
    d = len(next(iter(g.values())))
    f = 1+d+d*(d-1)+d*(d-1)**2-n
    paths = {(x, y): [] for x in g for y in g}
    h = {x: set() for x in g}
    for x in g:
        assert x not in g[x] and len(g[x]) == d and all(x in g[a] for a in g[x])
        for length in range(4):
            for p in walks(g, (x,), length):
                assert len(set(p)) == length + 1
                paths[x, p[-1]].append(p)
                if length == 2:
                    assert p[-1] not in g[x] and p[-1] not in h[x]
                    h[x].add(p[-1])
    e = {k: len(v)-1 for k, v in paths.items()}
    assert min(e.values()) >= 0
    b = {x: sum(e[x, y]**2 for y in g) for x in g}
    m = min(b.values())
    total = sum(b.values())
    assert total <= (d**3+d**2)*m+(3*d**2+2*d)*f**2
    assert (total-2*n*f)**3 <= n**3*f**4
    scale = lcm(*(v+1 for v in e.values()))
    sum_p, reciprocal_sum = 0, 0
    c5, c6 = 0, 0
    for x in g:
        assert sum(e[x, y] for y in g) == f
        Q = sum(e[x, y]*e[x, z] for y in g for z in h[y])
        assert sum(b[a] for a in g[x]) <= d*b[x]+Q
        near = sum(e[x, y]*e[x, z] for c in set(g[x]).union(h[x])
                   for y in g[c] for z in g[c] if y != z)
        cost = P = terms = 0
        for y in g:
            assert sum(e[x, w] for w in g[y]) == sum(e[a, y] for a in g[x])
            positions = set()
            for p, q in permutations(paths[x, y], 2):
                shifted = shift(x, y, p, q)
                a, c, r, s = shifted
                assert r in paths[a, c] and s in paths[a, c] and r != s
                assert shift(*shifted) == (x, y, p, q)
                assert (a, c) not in positions
                positions.add((a, c))
                cost += e[x, y]*(e[a, c]-1)
                P += scale//(e[a, c]+1)
                terms += 1
                if len(p)+len(q) == 7:
                    c5 += 1
                else:
                    assert len(p)+len(q) == 8
                    c6 += 1
        assert terms == b[x]+f and 0 <= cost <= near <= Q <= f**2
        assert (scale*b[x]-2*P)**3 <= near*f*P*scale**2
        assert scale*b[x]**3 <= (near*f+6*b[x]**2)*P
        sum_p += P
        if f:
            # Rayleigh quotient near/B is no larger than the spectral radius.
            reciprocal_sum += Fraction(1, Fraction(near, b[x])+Fraction(6*m, f))
    assert sum_p == n*f*scale
    if f:
        assert reciprocal_sum*m**2 <= n*f**2
    print(name, n, d, f, m, max(b.values()), c5, c6)
    return c5, c6, m != max(b.values())


def petersen(n, k):
    g = {i: set() for i in range(2*n)}
    for i in range(n):
        for v, w in ((i, (i+1) % n), (i, n+i), (n+i, n+(i+k) % n)):
            g[v].add(w)
            g[w].add(v)
    return g


def incidence(v, diff):
    g = {i: set() for i in range(2*v)}
    for i in range(v):
        for a in diff:
            y = v+(i+a) % v
            g[i].add(y)
            g[y].add(i)
    return g


def main():
    print("graph n degree f minB maxB ordered5 ordered6")
    for n in (5, 6, 7):
        check_graph(f"C{n}", {i: {(i+1) % n, (i-1) % n} for i in range(n)})
    check_graph("Petersen", petersen(5, 2))
    c5, c6, _ = check_graph("G(7,2)", petersen(7, 2))
    assert c5 and c6
    adj = [
        (2, 4, 6), (10, 11, 6), (0, 8, 9), (5, 9, 4),
        (0, 11, 3), (3, 7, 6), (0, 5, 1), (10, 8, 5),
        (7, 2, 11), (10, 3, 2), (7, 9, 1), (1, 4, 8),
    ]
    assert check_graph("cubic-12", dict(enumerate(adj)))[2]
    for v, diff in ((7, {0, 1, 3}), (13, {0, 1, 3, 9}), (21, {0, 1, 4, 14, 16})):
        check_graph(f"plane-{v}", incidence(v, diff))
    # The odd graph O4 has diameter 3 and girth 6.
    triples = list(combinations(range(7), 3))
    check_graph("O4", {p: {q for q in triples if set(p).isdisjoint(q)} for p in triples})


if __name__ == "__main__":
    main()
