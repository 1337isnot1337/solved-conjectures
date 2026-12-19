"""Construct prescribed disjoint visits and check the resulting words."""

from check_tours import reaches, semi_transitive
from itertools import combinations, permutations
from collections import Counter
from random import Random


def distances(n, edges):
    # A backwards edge costs one. A forwards edge costs zero.
    vs = range(n)
    d = [[0 if i == j else 3*n+1 for j in vs] for i in vs]
    for i, j in edges:
        d[i][j], d[j][i] = 0, 1
    for k in vs:
        for i in vs:
            for j in vs:
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def produce(n, edges, d, visits, levels):
    vs = range(n)
    sources = sorted(set(vs) - set(visits))
    assert not any(y in sources for x, y in edges)
    k = 2 + max(levels)
    ne = [set() for i in vs]
    for x, y in edges:
        ne[x].add(y)
        ne[y].add(x)
    h = [int(i in sources) for i in vs]
    word = []

    def legal(v):
        return all(0 <= v[i] - v[j] <= 1 for i, j in edges)

    def go(z):
        assert legal(z) and all(a <= b for a, b in zip(h, z))
        while h != z:
            for i in vs:
                if h[i] < z[i]:
                    h[i] += 1
                    if legal(h):
                        word.append(i)
                        break
                    h[i] -= 1
            else:
                raise AssertionError("No legal increment")

    for u, t in zip(visits, levels):
        assert h[u] <= t
        post = [max(h[x], t + 2 - d[x][u]) for x in vs]
        pre = [post[x] - 2*(x == u) - (x in ne[u]) for x in vs]
        go(pre)
        start = len(word)
        go(post)
        assert set(word[start:]) == ne[u] | {u}
        assert word[start] == word[-1] == u

    go([k] * n)
    # Place first copies of sources in the reverse order to their last copies.
    prefix = sorted(sources, key=word[::-1].index)
    w = prefix + word
    assert Counter(w) == {x: k for x in vs}
    for i, j in combinations(vs, 2):
        pair = [x for x in w if x in (i, j)]
        assert all(a != b for a, b in zip(pair, pair[1:])) == ((i, j) in edges)
    return k


def schedule(order, d):
    levels = []
    for i, u in enumerate(order):
        levels.append(max([0] + [levels[j]+2-d[u][v] for j, v in enumerate(order[:i])]))
    return levels


def samples(n):
    arcs = list(combinations(range(n), 2))
    rng = Random(4123 + n)
    if n <= 5:
        for m in range(1 << len(arcs)):
            yield {a for i, a in enumerate(arcs) if (m >> i) & 1}
    else:
        for _ in range(1200):
            p = rng.uniform(.08, .65)
            yield {a for a in arcs if rng.random() < p}


def run(n):
    rng = Random(19283 + n)
    count = savings = drops = 0
    for e in samples(n):
        if not e or not semi_transitive(e, reaches(n, e)):
            continue
        d = distances(n, e)
        vs = sorted({j for i, j in e})
        if n <= 5:
            orders = permutations(vs)
        else:
            orders = [vs] + [rng.sample(vs, len(vs)) for _ in range(7)]
        for order in orders:
            levels = schedule(order, d)
            k = produce(n, e, d, order, levels)
            count += 1
            savings += (k < 1 + len(vs))
            drops += any(a > b for a, b in zip(levels, levels[1:]))
    print(n, count, savings, drops, flush=True)


if __name__ == '__main__':
    for n in range(2, 10):
        run(n)
