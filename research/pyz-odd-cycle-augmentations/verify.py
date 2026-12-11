"""Finite checks of the ordered-gap and simultaneous-section constructions."""

from itertools import combinations, product
from collections import defaultdict


def bipartite(edges):
    adj = defaultdict(list)
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    seen = {}
    for v in adj:
        if v in seen:
            continue
        todo = [v]
        seen[v] = 0
        while todo:
            x = todo.pop()
            for y in adj[x]:
                if y in seen:
                    if seen[y] == seen[x]:
                        return False
                else:
                    seen[y] = 1 - seen[x]
                    todo.append(y)
    return True


def ordered_bits():
    # Enumerate actual ordered hypergraphs, then build their links from scratch.
    total = 0
    for n, j in ((6, 2), (6, 3), (5, 4)):
        tests = list(combinations(range(n), j))
        for mask in range(1 << (n * (j - 1))):
            links = defaultdict(list)
            for e in tests:
                if all(((mask >> (n * i + a)) ^ (mask >> (n * i + b))) & 1
                       for i, (a, b) in enumerate(zip(e, e[1:]))):
                    for x, y in combinations(e, 2):
                        stem = tuple(v for v in e if v != x and v != y)
                        links[stem].append((x, y))
            assert all(bipartite(pairs) for pairs in links.values())
            total += 1
    return total


def gap_graphs():
    # Flip each interior gap's bits to set its left attachment bit to 0.
    total = 0
    for j in range(2, 17):
        for switches in product(range(2), repeat=j - 2):
            edges = [((g, 0), (g, 1)) for g in range(j - 1)]
            for g, h in combinations(range(j - 1), 2):
                if all(switches[g:h-1]):
                    edges.append(((g, switches[g-1] if g else 0), (h, 0)))
            assert bipartite(edges)
            total += 1
    return total


def field_product(a, b):
    # Binary field of order four, u^2 = u + 1.
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a & 4:
            a ^= 7
        b >>= 1
    return value


def two_triples():
    triples = list(combinations(range(5), 3))
    # The high bit is a nonzero binary linear functional on this field.
    def section(labels, fixed):
        links = defaultdict(list)
        for e in triples:
            if all(field_product(labels[i][x] ^ labels[i][y], fixed[i]) & 2
                   for i, (x, y) in enumerate(zip(e, e[1:]))):
                for u, v in combinations(e, 2):
                    links[sum(e)-u-v].append((u, v))
        assert all(bipartite(pairs) for pairs in links.values())

    seed = ((0, 1, 2, 3, 1), (2, 3, 0, 1, 3))
    for fixed in product(range(4), repeat=2):
        section(seed, fixed)
    successes = sum(bool(field_product(a ^ b, c ^ d) & 2)
                    for a, b, c, d in product(range(4), repeat=4))
    assert successes == 4**4 * 3 // 8
    return successes


if __name__ == "__main__":
    print("ordered labellings", ordered_bits())
    print("gap graphs", gap_graphs())
    print("single test, two fibres, field order four", two_triples(), "of", 4**4)
