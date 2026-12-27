"""Finite checks for the radius-nine and partition estimates. Run with Python -B."""

from collections import Counter
from itertools import combinations, permutations
from random import Random

from check import walks
from check_local import incidence, petersen


def auxiliary_graphs(g, repeat):
    pairs = list(combinations(g, 2))
    rng = Random(1499)
    if len(g) <= 6:
        for mask in range(1 << len(pairs)):
            yield [pair for i, pair in enumerate(pairs) if mask >> i & 1]
        return
    for cutoff in range(max(repeat.values()) + 2):
        yield [(x, y) for x, y in pairs if repeat[x, y] >= cutoff]
    for _ in range(12):
        for size in (2, 4, 7):
            part = {x: rng.randrange(size) for x in g}
            yield [(x, y) for x, y in pairs if part[x] == part[y]]
        for den in (2, 6, 12, 24):
            yield [pair for pair in pairs if rng.randrange(den) == 0]


def ball(k, x, radius):
    seen = {x}
    frontier = {x}
    for _ in range(radius):
        frontier = {y for v in frontier for y in k[v]} - seen
        seen.update(frontier)
        if not frontier:
            break
    return seen


def check_instance(g, n, f, paths, e, edges):
    k = {x: set() for x in g}
    for x, y in edges:
        k[x].add(y)
        k[y].add(x)
    b = {x: g[x] & ball(k, x, 3) for x in g}
    volume = sum(len(ball(k, x, 9)) for x in g)
    weight = sum(v*v for (x, y), v in e.items() if y not in k[x])
    r = {x: len(b[x]) for x in b}
    kept = Counter((x, p[-1]) for x in b for p in walks(b, (x,), 3))
    h = {x: {p[-1] for p in walks(b, (x,), 2)} for x in b}
    for x in b:
        for y in b:
            assert kept[x, y] == sum(y in h[v] for v in b[x]) - (r[x]-1)*(y in b[x])
    deleted = [0, 0, 0]
    cross = 0
    error = 0
    large_deletions = 0
    for (x, y), family in paths.items():
        m = len(family)
        if m < 2:
            continue
        for i in range(3):
            deleted[i] += (m-1)*sum(p[i+1] not in b[p[i]] for p in family)
        error += (m-1-max(0, kept[x, y]-1))**2
        if m >= 3:
            missed = sum(q[2] not in k[p[1]] for p, q in permutations(family, 2))
            lost = sum(p[2] not in b[p[1]] for p in family)
            assert (m-1)*lost <= 3*missed
            large_deletions += lost
            cross += missed
    assert cross <= 2*weight
    assert deleted[0] == deleted[1] == deleted[2]
    assert error <= sum(deleted) <= 18*weight+6*n*f
    s = sum(deg**2 for deg in r.values())
    t = sum(kept.values())
    assert n+s+t <= volume+n*f
    assert sum(r[v]*len(h[v]) for v in b) == t+s-sum(r.values())
    assert sum((r[v]-1)*r[u] for v in b for u in b[v]) == t+s-sum(r.values())
    return int(len(set(r.values())) > 1), large_deletions


def check_graph(name, g):
    n, d = len(g), len(g[0])
    f = 1+d+d*(d-1)+d*(d-1)**2-n
    paths = {(x, y): [] for x in g for y in g}
    e = {}
    for x in g:
        assert len(g[x]) == d and x not in g[x] and all(x in g[y] for y in g[x])
        short = Counter(p[-1] for j in range(3) for p in walks(g, (x,), j))
        assert max(short.values()) == 1
        for p in walks(g, (x,), 3):
            assert len(set(p)) == 4
            paths[x, p[-1]].append(p)
        for y in g:
            e[x, y] = short[y]+len(paths[x, y])-1
            assert e[x, y] >= 0
        assert sum(e[x, y] for y in g) == f
    count = irregular = large = 0
    for edges in auxiliary_graphs(g, e):
        nonuniform, deleted = check_instance(g, n, f, paths, e, edges)
        irregular += nonuniform
        large += deleted
        count += 1
    print(name, n, d, f, count, irregular, large)
    return count, irregular, large


def main():
    if not __debug__:
        raise RuntimeError("This check needs Python assertions.")
    graphs = [(f"C{n}", {i: {(i+1) % n, (i-1) % n} for i in range(n)}) for n in (5, 6)]
    graphs.extend([("Petersen", petersen(5, 2)), ("G(7,2)", petersen(7, 2))])
    for v, diff in ((7, {0, 1, 3}), (13, {0, 1, 3, 9}), (21, {0, 1, 4, 14, 16})):
        graphs.append((f"plane-{v}", incidence(v, diff)))
    print("graph n degree f auxiliary_graphs irregular_retained deleted_middle_m_ge_3")
    totals = tuple(map(sum, zip(*(check_graph(name, g) for name, g in graphs))))
    assert all(totals)
    print("totals", *totals)


if __name__ == "__main__":
    main()
