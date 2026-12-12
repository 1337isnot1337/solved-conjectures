"""Exact small-graph checks for the residual identities and the linear bound."""
from fractions import Fraction
from itertools import combinations
from math import prod


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = [0] * n
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                if adj[u] & adj[v]:
                    break
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        else:
            yield adj


def sets(adj):
    for s in range(1 << len(adj)):
        free = (1 << len(adj)) - 1
        for i, nb in enumerate(adj):
            if s >> i & 1:
                if s & nb:
                    break
                free &= ~((1 << i) | nb)
        else:
            yield s, free


def check(adj):
    n = len(adj)
    data = list(sets(adj))
    a = max(s.bit_count() for s, _ in data)
    total = sum(s.bit_count() for s, _ in data)
    assert 289 * total < (n + 208 * a) * len(data)
    assert 6 * n - 13 * a <= sum(nb.bit_count() for nb in adj) // 2
    assert 35 * a < 4 * n or 4 * total < 3 * a * len(data)

    # Use activities num[v]/den[v]. Multiply every probability weight by
    # the product of all denominators, including those for unchosen vertices.
    for num, den in (([1] * n, [1] * n), (list(range(1, n + 1)), [2] * n)):
        occupied, available, expanded = ([0] * n for _ in range(3))
        z = 0
        for s, h in data:
            w = prod((num if s >> i & 1 else den)[i] for i in range(n))
            z += w
            for v, nb in enumerate(adj):
                if s >> v & 1:
                    occupied[v] += w
                if h >> v & 1:
                    available[v] += w
                    add = w
                    for i in range(n):
                        if nb & h & (1 << i):
                            assert add % den[i] == 0
                            add = add // den[i] * (den[i] + num[i])
                    expanded[v] += add
        for i in range(n):
            assert num[i] * available[i] == den[i] * occupied[i]
            assert expanded[i] + occupied[i] == z


if __name__ == "__main__":
    bounds = [Fraction(1)]
    for k in range(1, 22):
        bounds.append((1 + k * (k - 1) * bounds[-1]) / (1 + k * k))
    assert min(bounds) == bounds[-1] > Fraction(4, 35)
    assert 35 * 22 >= 4 * 192
    counts = []
    for n in range(1, 7):
        count = 0
        for adj in graphs(n):
            check(adj)
            count += 1
        counts.append(count)
    assert counts == [1, 2, 7, 41, 388, 5789]
    print(sum(counts), "labeled triangle-free graphs,", 2 * sum(counts), "activity cases")
