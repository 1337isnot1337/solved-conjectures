"""Exact tests for TRANSPORT.md. Run with python3 -B check_transport.py."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

from check import walks
from check_local import incidence, petersen, shift
from check_limit import plane, repeats


def maximum(pool, adj):
    if not pool:
        return 0
    v = next(iter(pool))
    rest = pool - {v}
    yes = 1 + maximum(rest & adj[v], adj)
    return yes if yes >= len(rest) else max(yes, maximum(rest, adj))


def check(g, custom=None):
    n = len(g)
    d = len(g[next(iter(g))])
    paths, bad, close = {}, {}, {}
    for x in g:
        assert len(g[x]) == d and all(x in g[a] for a in g[x])
        assert x not in g[x]
        row = {y: [] for y in g}
        for i in range(4):
            for path in walks(g, (x,), i):
                assert len(set(path)) == i+1
                if i <= 2:
                    assert not row[path[-1]]
                row[path[-1]].append(path)
        paths[x] = row
        bad[x] = {p[1] for r in row.values() if len(r) > 1 for p in r}
        close[x] = {y for y in g if x != y and any(len(p) <= 3 for p in row[y])}
    e = custom or {x: {y: len(paths[x][y])-1 for y in g} for x in g}
    f = sum(e[next(iter(g))].values())
    rep = {x: {y for y in g if e[x][y]} for x in g}
    omega, alpha, exc = {}, {}, {}
    distant = {y: set(g) - close[y] - {y} for y in g}
    b = min(sum(v*v for v in e[x].values()) for x in g)
    for x in g:
        assert sum(e[x].values()) == f and len(bad[x]) <= 2*f
        for y in g:
            assert e[x][y] == e[y][x] >= 0
            assert sum(e[a][y] for a in g[x]) == sum(e[x][a] for a in g[y])
        omega[x] = maximum(rep[x], close)
        alpha[x] = maximum(rep[x], distant)
        for y in rep[x]:
            exc[x, y] = bad[y] | {q for q in g[y] if
                                   q in rep[x] or g[q] & (rep[x]-{y})}
            assert len(exc[x, y]) <= 3*f
            total = sum(e[p][q] for p in g[x] for q in g[y])
            assert d*e[x][y] <= total <= d*e[x][y]+f
            failed = sum(not ((g[y]-exc[x, y]) & rep[p]) for p in g[x])
            assert (failed-len(exc[x, y]))*e[x][y] <= f
            if custom is None:
                for i, j in combinations(paths[x][y], 2):
                    for s, t in ((i, j), (j, i)):
                        a, c, r, u = shift(x, y, s, t)
                        assert r in paths[a][c] and u in paths[a][c]
                        assert r[1] == x
                        others = {l[-2] for l in paths[a][c] if l != r}
                        assert others <= rep[x] & g[c]
                        assert len(others) == e[a][c] <= omega[x]
    if custom is None and f:
        assert sum(Fraction(1, 1+w) for w in omega.values())*(b+f) <= n*f
    matched, paired, moved, mass = 0, 0, 0, [0, 0]
    for x in g:
        assert sum(max(0, omega[x]-alpha[p]) for p in g[x]) <= 4*f*omega[x]
        for p in g[x]:
            links = []
            for y in rep[x]:
                assert sum(e[p][q] for q in g[y]) >= e[x][y]
                for q in g[y] & rep[p] - exc[x, y]:
                    links.append((y, q))
                    if y not in exc[p, q]:
                        matched += 1
                        assert g[y] & rep[p] == {q}
                        assert g[q] & rep[x] == {y}
                        assert e[x][y] == e[p][q]
                        for j in (1, 2):
                            mass[j-1] += e[x][y]**j
            moved += len(links)
            for (y, q), (z, r) in combinations(links, 2):
                if y != z:
                    assert q != r
                    if z in close[y]:
                        paired += 1
                        assert r in distant[q]
    for j in (1, 2):
        total = sum(v**j for row in e.values() for v in row.values())
        assert 0 <= d*total-mass[j-1] <= 8*f*total
    return moved, paired, matched


def main():
    cases = [{x: {(x-1) % n, (x+1) % n} for x in range(n)} for n in (5, 6, 7)]
    cases += [petersen(5, 2), petersen(7, 2)]
    cases += [incidence(v, diff) for v, diff in
              ((7, {0, 1, 3}), (13, {0, 1, 3, 9}), (21, {0, 1, 4, 14, 16}))]
    triples = list(combinations(range(7), 3))
    cases.append({p: {q for q in triples if set(p).isdisjoint(q)} for p in triples})
    # A cubic graph with an edge outside every five- and six-cycle.
    cubic = [
        {1, 2, 3}, {0, 4, 5}, {0, 6, 7}, {0, 8, 9}, {1, 10, 11},
        {1, 12, 13}, {2, 8, 14}, {2, 15, 16}, {3, 6, 17}, {3, 18, 19},
        {4, 14, 18}, {4, 15, 17}, {5, 14, 19}, {5, 16, 17}, {6, 10, 12},
        {7, 11, 19}, {7, 13, 18}, {8, 11, 13}, {9, 10, 16}, {9, 12, 15},
    ]
    cases.append(dict(enumerate(cubic)))
    print(len(cases), "diameter-three-or-less graphs", list(map(check, cases)))

    # The transfer proof works independently of diameter with 'at least three'.
    # Use actual commuting matrices in higher girth for nonempty transfers.
    counts = Counter()
    for size in (18, 24, 26):
        g = petersen(size, 5)
        for weights in ({1: 1, 3: 2}, {1: 2, 3: 1, 7: 2}):
            # Each reflection is an automorphism. There are no fixed points.
            e = {x: dict.fromkeys(g, 0) for x in g}
            for x in g:
                for s, weight in weights.items():
                    e[x][x//size*size+(s-x) % size] += weight
            counts.update(dict(zip(("moved", "close pairs", "matched"), check(g, e))))
    assert min(counts.values()) > 0
    print("Six auxiliary commuting relations", dict(counts))

    pairs = 0
    for q in (2, 3, 5):
        g = plane(q)
        for x in g:
            row = repeats(g, x)
            assert len(row) == q*q and set(row.values()) == {q}
            for y, z in combinations(row, 2):
                assert len(g[y] & g[z]) == 1 and z not in g[y]
                pairs += 1
    print(pairs, "within-side plane pairs")


if __name__ == "__main__":
    main()
