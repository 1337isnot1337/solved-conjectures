"""Finite cross-checks for ODD-CORES.md, Python 3.10+."""
from itertools import combinations

from check import bits, graph, pairs
from check_odd_quotient import check, cycle, walks


def obstruction():
    # 7, 8, 9, 10 denote p, q, r, h.
    adj = graph(11, cycle(7) + [(i, j) for i, j in ((0, 7), (2, 8), (4, 9),
                                                   (7, 10), (8, 10), (9, 10))])
    two, three = walks(adj, 2), walks(adj, 3)
    edges = pairs(adj)
    full = (1 << 11) - 1
    independent = {p for p in range(full+1) if all(not adj[i] & p for i in bits(p))}
    compat = {p: {q for q in independent if not p & q and full ^ (p | q) in independent}
              for p in independent}
    holes = [(i, j) for i, j in combinations(range(11), 2)
             if not (two[i] | three[i]) >> j & 1]
    assert len(holes) == 4
    cases = 0
    for m in range(1 << len(holes)):
        rows = two.copy()
        for k in bits(m):
            i, j = holes[k]
            rows[i] |= 1 << j
            rows[j] |= 1 << i
        if not all(rows[i] in compat and rows[j] in compat[rows[i]] for i, j in edges):
            continue
        cases += 1
        # Any positive coordinate i needs a witness neighboring both that vertex
        # and i. Its row covers all neighbors of i and is compatible with both.
        possible = {p for p in independent if all(
            any(not (adj[i] & ~q) for q in compat[p] & compat[rows[i]]) for i in bits(p))}
        assert all(p in possible for p in rows)
        u, v = (3, 9) if rows[8] >> 5 & 1 else (1, 7)
        def second(x):
            return {q for p in compat[rows[x]] & possible if not (adj[x] & ~p)
                    for q in compat[p] & possible if q >> x & 1}
        assert all(not compat[p] & second(v) for p in second(u))
    assert cases == 2
    print("Eleven vertices:", cases, "row systems, both obstructed")


def cycles(adj):
    def extend(path):
        if len(path) == 7:
            if adj[path[0]] >> path[-1] & 1 and path[1] < path[-1]:
                yield path
            return
        for j in bits(adj[path[-1]]):
            if j > path[0] and j not in path:
                yield from extend(path + [j])
    for i in range(len(adj)):
        yield from extend([i])


def paths(adj, c):
    off = sum(1 << i for i in range(len(adj)) if i not in c)
    return [[(s, t) for s in bits(adj[u] & off)
             for t in bits(adj[s] & adj[c[(i+3) % 7]] & off)] for i, u in enumerate(c)]


def verify(adj):
    check(adj, len(adj))
    total = 0
    for c in cycles(adj):
        total += 1
        arms = paths(adj, c)
        a = list(map(len, arms))
        n = 7 + 2*sum(a) + sum(x*(a[(i+1) % 7]+a[(i+2) % 7]) for i, x in enumerate(a))
        assert len(adj) == n
        for i, u in enumerate(c):
            assert adj[u].bit_count() == 2 + a[i] + a[i-3]
            for s, t in arms[i]:
                assert adj[s].bit_count() == 2 + a[(i+1) % 7] + a[(i+2) % 7]
                assert adj[t].bit_count() == 2 + a[i-1] + a[i-2]
                changed = c.copy()
                changed[(i+1) % 7], changed[(i+2) % 7] = s, t
                expected = a.copy()
                expected[i-2], expected[(i+2) % 7] = a[(i+2) % 7], a[i-2]
                assert list(map(len, paths(adj, changed))) == expected
    assert total
    print("Vertices and undirected 7-cycles:", len(adj), total)


if __name__ == "__main__":
    obstruction()
    triples = list(map(set, combinations(range(7), 3)))
    odd = graph(35, ((i, j) for i, j in combinations(range(35), 2)
                     if triples[i].isdisjoint(triples[j])))
    small = graph(12, cycle(12) + [(i, i+6) for i in (0, 2, 4)])
    for g in (graph(7, cycle(7)), small, odd):
        verify(g)
    c = [triples.index({(i-2) % 7, i, (i+2) % 7}) for i in range(7)]
    image = dict(enumerate(c))
    for arms, targets in zip(paths(small, list(range(7))), paths(odd, c)):
        if arms:
            assert len(arms) == len(targets) == 1
            image.update(zip(arms[0], targets[0]))
    z, = set(range(12)) - image.keys()
    x, y = bits(small[z])
    image[z], = bits(odd[image[x]] & odd[image[y]])
    assert len(set(image.values())) == 12
    for i, j in combinations(range(12), 2):
        assert small[i] >> j & 1 == odd[image[i]] >> image[j] & 1
    print("Embedding:", [image[i] for i in range(12)])
