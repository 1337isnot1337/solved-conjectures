"""Check the two different gap constructions of pairs.md by reading the words."""

from collections import Counter
from itertools import combinations, pairwise, permutations

from check_half import verify
from check_schedule import samples
from check_tours import reaches, semi_transitive


def construct(n, edges, rel, b, x, y, gap, prefix):
    vs = range(n)
    a = set(vs) - set(b)
    d = [[0 if i == j or (i, j) in rel else
          2 if (j, i) in rel and (j, i) not in edges else 1
          for j in vs] for i in vs]
    upper = {z for z in b if d[y][z] == 0}
    for i in a:
        if not any((i, z) in edges for z in upper):
            for z in upper:
                d[i][z], d[z][i] = 0, 2

    t = b[0]
    early = {i for i in a if d[i][x] == 1 and (i, t) in edges}
    pred = {i for i in a if d[i][x] == 0}
    h = [int(i in a or (prefix and i == x)) for i in vs]
    word = []

    def go(g, before=()):
        assert all(h[i] <= g[i] for i in vs)
        while h != g:
            for i in vs:
                if h[i] == g[i] or any(j == i and h[u] < g[u] for u, j in before):
                    continue
                h[i] += 1
                if all(h[j] - h[u] <= d[u][j] for u, j in permutations(vs, 2)):
                    word.append(i)
                    break
                h[i] -= 1
            else:
                raise AssertionError('No legal increment')

    level = 0
    for z in b:
        go([level + d[z][i] for i in vs])
        if z in (x, y):
            continue
        before = {(y, i) for i in a if (y, z) in edges and (i, z) in edges
                  and (i, y) not in edges}
        if prefix and z == t:
            before.update((u, i) for u in early for i in pred if (i, z) in edges)
        go([level + 2 - d[i][z] for i in vs], before)
        level += 1
        if z == gap:
            go([max(h[i], level + 1 - d[i][x]) for i in vs])

    k = len(b) - 1
    go([k] * n)
    first = sorted(a, key=word.index, reverse=True)
    if prefix:
        at = min([first.index(i) for i in early] + [len(first)])
        assert pred <= set(first[:at])
        first.insert(at, x)
    verify(first + word, n, k, edges)


def graphs(n):
    if n != 6:
        yield from samples(n)
        return
    arcs = list(combinations(range(n), 2))
    for bits in range(1 << len(arcs)):
        yield {e for i, e in enumerate(arcs) if bits >> i & 1}


def run(n):
    counts = Counter()
    for e in graphs(n):
        rel = reaches(n, e)
        b = sorted({v for u, v in e})
        if len(b) < 4 or not semi_transitive(e, rel):
            continue
        tails = [u for u, v in pairwise(b) if (u, v) in rel]
        for x, y in permutations(tails, 2):
            if (y, x) in rel:
                continue
            if (b[0] not in (x, y) and b[1] != x
                    and all((u, x) not in rel for u in b)):
                construct(n, e, rel, b, x, y, b[0], True)
                counts[1] += 1
            for u, v in pairwise(b[:b.index(x)]):
                if u not in (x, y) and (u, x) in rel and (v, x) not in rel:
                    construct(n, e, rel, b, x, y, u, False)
                    counts[2] += 1
    print(n, counts[1], counts[2], flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    for n in range(5, 11):
        run(n)
    # Two triangles sharing a top, with one additional minimal vertex.
    e = {(0, 2), (0, 3), (3, 4), (1, 5), (5, 6),
         (3, 7), (5, 7), (0, 7), (1, 7)}
    construct(8, e, reaches(8, e), list(range(2, 8)), 5, 3, 2, True)
