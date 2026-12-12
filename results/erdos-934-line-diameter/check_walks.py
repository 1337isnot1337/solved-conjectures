"""Finite support, error and spectral checks for WALKS.md."""
from itertools import combinations

from check import bits, graph, line_check, pairs


def check(adj, k):
    line_check(adj, k + 1)
    n = len(adj)
    vertices = range(n)
    degrees = [row.bit_count() for row in adj]
    d = max(degrees)
    oriented = [(x, y) for x in vertices for y in bits(adj[x])]
    assert len(oriented) == sum(degrees)
    walks = [[int(x == y) for y in vertices] for x in vertices]
    for _ in range(k):
        walks = [[sum(walks[u][y] for u in bits(adj[x])) for y in vertices]
                 for x in vertices]
    support = [[int(a > 0) for a in row] for row in walks]
    reach = [[sum(support[u][y] for u in bits(adj[x])) for y in vertices]
             for x in vertices]
    adjacent = sum(support[x][y] * reach[x][y] for x in vertices for y in vertices)
    assert adjacent == sum(support[x][y] * support[x][v]
                           for x in vertices for y, v in oriented)
    counted = trace = excess = 0
    for x in vertices:
        for y in vertices:
            counted += degrees[x] * support[x][y] * degrees[y]
            trace += reach[x][y] * reach[y][x]
            if not support[x][y]:
                both = sum(reach[x][v] for v in bits(adj[y]))
                forced = (degrees[x] - reach[x][y]) * (degrees[y] - reach[y][x])
                assert both >= forced
                excess += both - forced
    assert excess <= 2*d*adjacent
    surplus = 0
    for x, u in oriented:
        assert len(oriented) <= 2*(degrees[x] + degrees[u])*d**k
        for y, v in oriented:
            a, b = support[x][y], support[x][v]
            c, e = support[u][y], support[u][v]
            if not (c or e):
                assert a + b >= 1
            surplus += (a or e) * (b or c)
    assert 4*counted - 2*trace - len(oriented)**2 == surplus
    if not adjacent:
        assert excess == surplus == 0
    return bool(adjacent), bool(excess), min(degrees) != d


def examples(k):
    for n in range(3, 2*k+4):
        yield graph(n, [(x, (x+1) % n) for x in range(n)])
    for n in range(2, k+4):
        yield graph(n, [(x, x+1) for x in range(n-1)])
    yield graph(8, combinations(range(8), 2))
    yield graph(7, [(x, y) for x in range(2) for y in range(2, 7)])
    # A short odd cycle with leaves and chords.
    g = graph(7, [(x, (x+1) % 7) for x in range(7)])
    yield graph(9, pairs(g) + [(0, 7), (2, 8), (0, 3)])


if __name__ == "__main__":
    for k in range(3, 9):
        checks = [check(adj, k) for adj in examples(k)]
        assert all(set(flags) == {False, True} for flags in zip(*checks))
        if k % 2:
            # Clear denominators in the trace comparison for lambda = j/20.
            for j in range(-20, 21):
                assert (2*j**(2*k)*20**2 - j**(2*k+2)
                        <= j**(2*k-2)*20**4 <= j**(k+1)*20**(k+1))
        print(f"k={k}, {len(checks)} finite graph checks passed")
