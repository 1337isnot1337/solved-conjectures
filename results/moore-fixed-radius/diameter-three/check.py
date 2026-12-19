"""Direct path and cycle enumeration for the diameter-three entropy bound."""
from collections import Counter
from itertools import combinations


def walks(g, path, steps):
    if not steps:
        yield path
        return
    for v in g[path[-1]]:
        if len(path) == 1 or v != path[-2]:
            yield from walks(g, path + (v,), steps-1)


def check(name, g):
    n = len(g)
    d = len(next(iter(g.values())))
    f = 1+d+d*(d-1)+d*(d-1)**2-n
    assert all(len(g[x]) == d and x not in g[x] for x in g)
    assert all(x in g[y] for x in g for y in g[x])
    w, e = {}, {}
    for x in g:
        short = Counter(p[-1] for j in range(3) for p in walks(g, (x,), j))
        assert max(short.values()) == 1
        long = Counter(p[-1] for p in walks(g, (x,), 3))
        for y in g:
            w[x, y] = long[y]
            e[x, y] = long[y]+short[y]-1
            assert e[x, y] >= 0
        assert sum(e[x, y] for y in g) == f
    cycles = [p for x in g for p in walks(g, (x,), 5)
              if len(set(p)) == 6 and x in g[p[-1]]]
    assert len(cycles) == sum(v*(v-1) for v in w.values())
    assert abs(len(cycles)-sum(v*v for v in e.values())) <= n*f
    for b in range(1, max(e.values())+2):
        kept = [p for p in cycles if min(e[p[j], p[j+3]] for j in range(3)) >= b]
        assert len(cycles)-len(kept) <= 3*b*n*f
        assert len({p[:5] for p in kept}) == len(kept)
        for x in g:
            support = {p[1:4] for p in kept if p[0] == x}
            assert b*len(support) <= (b+1)*f
        assert b**4*len(kept)**3 <= n**3*((b+1)*f)**4
    print(name, "defect", f, "max surplus", max(e.values()), "ordered C6", len(cycles))


if __name__ == "__main__":
    for n in (5, 6, 7):
        check(f"C{n}", {x: {(x-1) % n, (x+1) % n} for x in range(n)})
    pairs = list(combinations(range(5), 2))
    check("Petersen", {p: {q for q in pairs if set(p).isdisjoint(q)} for p in pairs})
    # Incidence graphs of two cyclic projective planes.
    for v, diff in ((7, {0, 1, 3}), (13, {0, 1, 3, 9})):
        graph = {x: set() for x in range(2*v)}
        for x in range(v):
            for t in diff:
                y = v+(x+t) % v
                graph[x].add(y)
                graph[y].add(x)
        check(f"incidence-{v}", graph)
