"""Finite checks for the deterministic two-node prefix threshold."""
from itertools import combinations
from math import comb
from check_two_node_iid import lca, above


def threshold(a, b):
    p = (a - 1).bit_length() - 1
    return comb(p + b - 2, p)


def ranks(node, height, bits):
    if height == 0:
        return 0, 0
    l = ranks(2 * node, height - 1, bits)
    r = ranks(2 * node + 1, height - 1, bits)
    return tuple(max(l[c], r[c], 1 + min(l[c], r[c]) if bits >> node & 1 == c else 0)
                 for c in (0, 1))


def check():
    counts = [0, 0]
    for m in range(1, 4):
        for mask in range(1 << ((1 << m) - 1)):
            assert sum(ranks(1, m, mask << 1)) >= m
            counts[0] += 1
        nodes = [(d, i) for d in range(m) for i in range(1 << d)]
        pairs = [(u, v) for u in nodes for v in nodes if above(u, v)]
        idx = {uv: i for i, uv in enumerate(pairs)}
        n = 1 << m
        tc = {}
        for x, y, z in combinations(range(n), 3):
            tc[x, y, z] = idx[lca(x, z, m), max(lca(x, y, m), lca(y, z, m))]
        signatures = [set(tc[t] for t in combinations(S, 3))
                      for k in range(2, n + 1) for S in combinations(range(n), k)]
        sizes = [k for k in range(2, n + 1) for _ in combinations(range(n), k)]
        for mask in range(1 << len(pairs)):
            maxima = [2, 2]
            for size, sig in zip(sizes, signatures):
                for c in (0, 1):
                    if all((mask >> i) & 1 == c for i in sig):
                        maxima[c] = max(maxima[c], size)
            for a in range(2, n + 1):
                for b in range(2, n + 1):
                    if m >= threshold(a, b):
                        assert maxima[0] >= a or maxima[1] >= b
                        assert maxima[1] >= a or maxima[0] >= b
            counts[1] += 1
    print("node labelings and pair tables checked:", *counts)


if __name__ == "__main__":
    check()
