"""Finite checks for codegree and rigidity. Standard library only. Failures raise exceptions.

Ranks are computed modulo a prime for random points. Such a rank is a lower bound for the generic rank, so "rigid" is
proved for the sampled graphs. The samples do not prove the theorems, which hold for all graphs.
"""
import random
from itertools import combinations
from math import comb

P = 2**31 - 1


def need(condition, *info):
    if not condition:
        raise RuntimeError(info)


def rigidity_rank(neighbours, d, rng):
    n = len(neighbours)
    p = [[rng.randrange(P) for _ in range(d)] for _ in range(n)]
    rows = {}
    for i, j in combinations(range(n), 2):
        if j not in neighbours[i]:
            continue
        v = [0] * (d * n)
        for s in range(d):
            v[d * i + s] = (p[i][s] - p[j][s]) % P
            v[d * j + s] = (p[j][s] - p[i][s]) % P
        for c in range(d * n):
            if v[c] == 0:
                continue
            if c not in rows:
                inverse = pow(v[c], P - 2, P)
                rows[c] = [x * inverse % P for x in v]
                break
            f = v[c]
            v = [(x - f * y) % P for x, y in zip(v, rows[c])]
    return len(rows)


def codegree(neighbours):
    return min(len(neighbours[i] & neighbours[j]) for i, j in combinations(range(len(neighbours)), 2))


def complete(n):
    return [set(range(n)) - {i} for i in range(n)]


def minimal_graph(n, d, rng):
    """Remove edges of the complete graph in random order as long as all codegrees stay at least d."""
    g = complete(n)
    count = {frozenset(e): n - 2 for e in combinations(range(n), 2)}
    edges = list(combinations(range(n), 2))
    rng.shuffle(edges)
    for u, v in edges:
        changed = [frozenset((u, w)) for w in g[v] - {u}] + [frozenset((v, w)) for w in g[u] - {v}]
        if all(count[e] > d for e in changed):
            for e in changed:
                count[e] -= 1
            g[u].remove(v)
            g[v].remove(u)
    need(codegree(g) >= d, "codegree", n, d)
    return g


def full(n, d):
    return d * n - comb(d + 1, 2)


def main():
    rng = random.Random(20261227)

    # Theorem 1 on edge-minimal samples with n = d^3 and slightly more vertices.
    for d, orders, repeats in ((2, range(8, 14), 20), (3, range(27, 30), 5), (4, (64,), 1)):
        fewest = None
        for n in orders:
            for _ in range(repeats):
                g = minimal_graph(n, d, rng)
                need(rigidity_rank(g, d, rng) == full(n, d), "not rigid", n, d)
                edges = sum(map(len, g)) // 2
                need(edges >= full(n, d), "edge count", n, d)
                fewest = min(fewest or (edges - full(n, d), n), (edges - full(n, d), n))
        print(f"d={d}: {len(orders) * repeats} edge-minimal graphs of codegree at least {d} are rigid; "
              f"smallest surplus of edges {fewest[0]} (n={fewest[1]})")

    # Sharpness: two complete graphs with d common vertices.
    for d in range(1, 6):
        for a, b in ((2, 2), (2, 3), (4, 3)):
            n = d + a + b
            first, second = set(range(d + a)), set(range(d)) | set(range(d + a, n))
            g = [((first if i in first else set()) | (second if i in second else set())) - {i} for i in range(n)]
            need(codegree(g) == d, "two cliques", d, n)
            need(rigidity_rank(g, d, rng) == full(n, d), "two cliques rigid", d, n)
            need(rigidity_rank(g, d + 1, rng) < full(n, d + 1), "two cliques flexible", d, n)
    print("two complete graphs with d common vertices: codegree d, rigid in dimension d, flexible in dimension d+1")

    # A condition on n is needed.
    g = [set(range(14)) - {i, i ^ 1} for i in range(14)]
    need(codegree(g) == 10 and sum(map(len, g)) == 168 and full(14, 10) == 85, "matching")
    need(rigidity_rank(g, 10, rng) <= 84, "matching rank")
    print("K_14 without a perfect matching: codegree 10, 84 edges, flexible in dimension 10")

    # The union bound in the proof of Theorem 2, in exact integers.
    for d in range(5, 101):
        n = d**3 - 1
        need(comb(4 * d, d) * 3 ** (16 * d) * comb(n, 2) < 4 ** (16 * d), "union bound", d)
    print("the union bound in the proof of Theorem 2 holds for 5 <= d <= 100")


if __name__ == "__main__":
    main()
