"""Small examples and controls for ODD-QUOTIENT.md, Python 3.10+."""
from itertools import combinations

from check import bits, graph, line_check, pairs, truncated_witt, union
from check_girth_six import plane
from check_split_planes import split


def walks(adj, k):
    rows = [1 << x for x in range(len(adj))]
    for _ in range(k):
        rows = [union(adj[y] for y in bits(row)) for row in rows]
    return rows


def check(adj, order):
    line_check(adj, 3)
    full = (1 << len(adj))-1
    missing = [full ^ row for row in walks(adj, 5)]
    blocks = list(dict.fromkeys(missing))
    assert len(blocks) == order
    assert all(missing[x] == sum(1 << y for y, b in enumerate(missing) if b == missing[x])
               for x in range(len(adj)))
    images = [sum(1 << i for i, b in enumerate(blocks) if b & row) for row in adj]
    base = [images[next(bits(b))] for b in blocks]
    assert all(images[x] == base[i] for i, b in enumerate(blocks) for x in bits(b))
    assert all(row == ((1 << order)-1) ^ (1 << i)
               for i, row in enumerate(walks(base, 5)))
    line_check(base, 3)
    for i, j in combinations(range(order), 2):
        common = base[i] & base[j]
        assert common.bit_count() <= 1
        if common:
            middle = blocks[next(bits(common))]
            assert all(adj[x] & adj[y] & middle for x in bits(blocks[i]) for y in bits(blocks[j]))


def product(adj, relation):
    n = len(relation)
    return graph(len(adj)*n, ((u*n+i, v*n+j) for u, v in pairs(adj)
                             for i, row in enumerate(relation) for j in bits(row)))


def cycle(n):
    return [(i, (i+1) % n) for i in range(n)]


if __name__ == "__main__":
    triples = list(map(set, combinations(range(7), 3)))
    odd = graph(35, ((i, j) for i, j in combinations(range(35), 2)
                     if triples[i].isdisjoint(triples[j])))
    for base in (graph(7, cycle(7)), graph(12, cycle(12) + [(i, i+6) for i in (0, 2, 4)]), odd):
        check(base, len(base))
        for n in (2, 3):
            check(product(base, [(1 << n)-1]*n), len(base))
        print("Base and twin expansions:", len(base))
    for p in (2, 3):
        incidence = plane(p)
        n = len(incidence)//2
        check(incidence, 2)
        check(split(incidence, 0, incidence[0] & -incidence[0]), 7)
        check(product(odd, [row >> n for row in incidence[:n]]), 35)
        print("Plane, split and incidence product:", p)
    assert walks(truncated_witt(), 5)[0] & 1
    folded = [sum(1 << (x ^ s) for s in (1, 2, 4, 8, 16, 32, 63)) for x in range(64)]
    assert all(not (row >> i & 1) for i, row in enumerate(walks(folded, 5)))
    try:
        line_check(folded, 3)
    except AssertionError:
        print("Both negative controls excluded")
    else:
        raise AssertionError("unexpected folded cube line diameter")
