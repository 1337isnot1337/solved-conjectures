"""Finite checks of the shortened visits and bipartite words in half.md."""

from collections import Counter
from itertools import combinations, pairwise

from check_schedule import samples
from check_tours import reaches, semi_transitive


def verify(word, n, k, edges):
    assert Counter(word) == {x: k for x in range(n)}
    for x, y in combinations(range(n), 2):
        p = (u for u in word if u in (x, y))
        assert all(i != j for i, j in pairwise(p)) == ((x, y) in edges)


def bipartite(n, edges, a, b):
    m = max(2, len(b))
    b = b + list(range(n, n + m - len(b)))
    deg = Counter(x for x, y in edges)
    word = []
    for i, x in enumerate(b):
        row = sorted(deg, key=lambda u: (deg[u], -u if i else u))
        word += [x] + [u for u in row if (u, x) in edges] + [x]
        word += [u for u in row if (u, x) not in edges]
        word += [u for u in b if u not in (x, b[(i + 1) % m])]
    for u in a - deg.keys():
        word += [u] * m
    verify([u for u in word if u < n], n, m, edges)


def shorten(n, edges, rel, a, order, marks):
    # The labels give a linear extension. Use adjacent covers in this order.
    vs = range(n)
    d = [[0 if i == j or (i, j) in rel else
          2 if (j, i) in rel and (j, i) not in edges else 1
          for j in vs] for i in vs]
    for x in a:
        for u in order:
            if not any((x, z) in edges and d[u][z] == 0 for z in order):
                d[x][u], d[u][x] = 0, 2

    extra = {}
    for z in set(order) - marks:
        pred = {u for u, v in edges if v == z}
        extra[z] = {(y, x) for y in marks & pred for x in a & pred
                    if (x, y) not in edges}
        arcs = rel | extra[z]
        while pred:
            ready = pred - {j for i, j in arcs if i in pred}
            if not ready:
                assert len(marks) >= 2
                return False
            pred -= ready

    h = [int(i in a) for i in vs]
    word = []

    def go(target, before=()):
        assert all(h[i] <= target[i] for i in vs)
        while h != target:
            for u in vs:
                if h[u] == target[u] or any(y == u and h[x] < target[x]
                                            for x, y in before):
                    continue
                h[u] += 1
                if all(0 <= h[i] - h[j] <= 1 for i, j in edges):
                    word.append(u)
                    break
                h[u] -= 1
            else:
                raise AssertionError('No legal letter')

    level = 0
    for z in order:
        go([level + d[z][i] for i in vs])
        if z not in marks:
            go([level + 2 - d[i][z] for i in vs], extra[z])
            level += 1
    k = len(order) - len(marks) + 1
    go([k] * n)
    verify(sorted(a, key=word[::-1].index) + word, n, k, edges)
    return True


def run(n):
    counts = Counter()
    for edges in samples(n):
        rel = reaches(n, edges)
        if not semi_transitive(edges, rel):
            continue
        b = sorted({v for u, v in edges})
        a = set(range(n)) - set(b)
        if not any(x in b for x, y in edges):
            bipartite(n, edges, a, b)
            counts['bipartite'] += 1
            continue
        tails = [x for x, y in pairwise(b) if (x, y) in rel]
        for size in range(1, len(tails) + 1):
            for ys in combinations(tails, size):
                if rel.intersection(combinations(ys, 2)):
                    continue
                if shorten(n, edges, rel, a, b, set(ys)):
                    counts['one' if size == 1 else 'several'] += 1
                else:
                    counts['excluded'] += 1
    print(n, *(counts[key] for key in ('bipartite', 'one', 'several', 'excluded')))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    for n in range(4, 11):
        run(n)
    # Two triangles sharing their top, with one private successor per mark.
    graph = {(0, 2), (2, 3), (1, 4), (4, 5), (2, 6), (4, 6), (0, 6), (1, 6)}
    order = [2, 3, 4, 5, 6]
    assert not shorten(7, graph, reaches(7, graph), {0, 1}, order, {2, 4})
    for i in (2, 4):
        assert shorten(7, graph, reaches(7, graph), {0, 1}, order, {i})
