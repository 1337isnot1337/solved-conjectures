"""Check the two outcomes of tree.md. Run under Python 3 with assertions."""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_fractional import build, cost
from check_tours import reaches, semi_transitive


def test(parents, perm, extras, counts):
    k = len(parents)
    n = 2*k+1
    x = set(perm[:k+1])
    s = set(perm[k+1:])
    edges = {tuple(sorted((perm[i], perm[k+1+j]))) for j, p in enumerate(parents)
             for i in (p, j+1)}
    edges.update(extras)
    reach = reaches(n, edges)
    if not semi_transitive(edges, reach):
        return
    vs = range(n)
    adj = [{v for v in vs if tuple(sorted((u, v))) in edges} for u in vs]
    c = [[0 if i == j or (i, j) in reach else
          2 if (j, i) in reach and i not in adj[j] else 1 for j in vs] for i in vs]
    # The matching pairs each nonroot with the edge label that introduced it.
    mate = dict(zip(perm[k+1:], perm[1:k+1]))
    g = {perm[0]: 0}
    tree = {u: {} for u in x}
    while set(g) != x:
        v, w = next((v, w) for v in g for w in sorted(s & adj[v]) if mate[w] not in g)
        u = mate[w]
        tree[u][v] = tree[v][u] = w
        g[u] = g[v]+1-c[v][w]-c[w][u]
    good = None
    for v in x:
        paths = {v: (v,)}
        stack = [v]
        while stack:
            u = stack.pop()
            for z, w in tree[u].items():
                if z not in paths:
                    paths[z] = paths[u]+(w, z)
                    stack.append(z)
        for u, path in paths.items():
            if u == v:
                continue
            counts['directions'] += 1
            p = cost(c, path)
            assert len(set(path)) == len(path)
            assert p == len(path)//2+g[v]-g[u]+c[u][v]
            if p <= len(path)//2:
                covered = set(path)
                cycles = [path]
                while x - covered:
                    z, w = next((z, w) for b in sorted(x & covered)
                                for z, w in tree[b].items() if z not in covered)
                    assert w not in covered and w in adj[z]
                    covered.update((z, w))
                    cycles.append((z, w))
                assert covered == set(vs)
                good = cycles
    if good:
        d, order = build(c, good, adj)
        assert set(order) == set(vs) and cost(d, order) <= k
        counts['tour'] += 1
    else:
        assert all(c[u][v] == 1+g[u]-g[v] for u, v in permutations(x, 2))
        f = [min(c[v][u]-g[v] for v in x) for u in vs]
        d = [[c[u][v]+f[u]-f[v] for v in vs] for u in vs]
        assert all(d[u][v] >= 0 for u, v in product(vs, repeat=2))
        assert all(d[u][v] == 1 for u, v in permutations(x, 2))
        assert all(d[u][v] == 0 for u in x for v in adj[u])
        counts['sources'] += 1
        counts['nonconstant'] += len(set(g.values())) > 1


if __name__ == '__main__':
    rng = Random(14512026)
    counts = Counter()
    for p in permutations(range(5)):
        test([0, 1], p, [], counts)
    for k in range(3, 9):
        for _ in range(140):
            parents = [rng.randrange(i) for i in range(1, k+1)]
            perm = rng.sample(range(2*k+1), 2*k+1)
            extra = {tuple(sorted((u, v))) for u, v in product(perm[:k+1], perm[k+1:])
                     if rng.random() < .08}
            test(parents, perm, extra, counts)
    print(counts)
