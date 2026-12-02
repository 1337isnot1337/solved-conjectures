from itertools import combinations, permutations
from random import Random

rng = Random(86)

def cube(n):
    edges = [(x, i) for x in range(1 << n) for i in range(n) if x >> i & 1 == 0]
    ix = {e: k for k, e in enumerate(edges)}
    squares = []
    for i, j in combinations(range(n), 2):
        for x in range(1 << n):
            if (x >> i | x >> j) & 1 == 0:
                squares.append(tuple(ix[e] for e in ((x, i), (x, j), (x ^ (1 << i), j), (x ^ (1 << j), i))))
    return edges, squares

edges, sq = cube(3)
masks = [sum(1 << j for j in s) for s in sq]
free = [g for g in range(1 << len(edges)) if all(g & s != s for s in masks)]
count = 0
for rule in range(1 << 9):
    model = sum((((rule >> (3 * i + x.bit_count())) & 1) << j) for j, (x, i) in enumerate(edges))
    for h in free:
        assert h.bit_count() <= 8 + 3 * (model & ~h).bit_count() + (h & ~model).bit_count()
        count += 1
print(f'Q3 model/graph pairs checked: {count}')

grp = list(permutations(range(3)))
def mul(a, b):
    return tuple(a[b[i]] for i in range(3))
def inv(a):
    return tuple(a.index(i) for i in range(3))
e = grp[0]

for n in range(1, 10):
    edges, sq = cube(n)
    M = 1 << n
    canonical = [bool(i == 0 or x.bit_count() % 2 == 0) for x, i in edges]
    assert 4 * sum(canonical) == (n + 1) * M
    assert all(not all(canonical[j] for j in s) for s in sq)
    for _ in range(100):
        gs = rng.choices(grp, k=n)
        selectors = [{(a, b) for a in grp for b in grp if rng.randrange(2)} for _ in gs]
        products = []
        labels = []
        for x in range(M):
            p = e
            h = []
            for i, g in enumerate(gs):
                h.append(mul(mul(p, g), inv(p)))
                if x >> i & 1:
                    p = mul(p, g)
            products.append(p)
            labels.append(h)

        for x, i in edges:
            y = x ^ (1 << i)
            h = labels[x][i]
            assert mul(h, products[x]) == products[y]
            assert [j for j in range(n) if labels[x][j] == h] == [j for j in range(n) if labels[y][j] == h]

        model = {j for j, (x, i) in enumerate(edges) if (products[x], products[x ^ (1 << i)]) in selectors[i]}
        graph = {j for j in range(len(edges)) if rng.randrange(3) or j in model}
        for s in sq:
            if all(j in graph for j in s):
                graph.remove(rng.choice(s))
        assert all(not all(j in graph for j in s) for s in sq)
        rhs4 = n * M + sum(len(set(h)) for h in labels) + 12 * len(model - graph) + 4 * len(graph - model)
        assert 4 * len(graph) <= rhs4
print('Ordered group tests: 900 S3 models, dimensions 1–9')
