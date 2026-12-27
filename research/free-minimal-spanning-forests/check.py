"""Checks for PROOF.md. The proof does not depend on this program."""
import math
import random
from fractions import Fraction as F

import numpy as np


def psi_a(p, a):
    return 1 - (1 - p**4) * (1 - p**3 * a * a) ** 32


# Theorem A at p0 = 1/2, exactly.
assert psi_a(F(1, 2), F(1, 8)) < F(1, 8) and psi_a(F(1, 2), F(1, 2)) > F(1, 2)

# Theorem B: numbers used at the low and the high point.
m = 100
assert F(3, 4) * (1 + F(1, 15)) == F(4, 5)
assert F(3, 4) * F(4, 5) / (1 - F(4, 5)) == 3
assert 1 - 0.95 ** (m - 1) > 0.993
assert 1 - math.exp(-1.485 * 0.55) > 0.55 and 0.55 * 0.99 > 0.544
assert (1 - math.exp(-0.75 * 1.088 / 2)) ** 2 > 0.11 > 1 / 20
print("inequalities: ok")

random.seed(1)


def cost(depth):
    """Smallest p at which the terminals of G_depth are joined."""
    best = max(random.random() for _ in range(4))
    for _ in range(32 if depth else 0):
        edges = max(random.random() for _ in range(3))
        if edges < best:
            first = cost(depth - 1)
            if first < best:
                best = min(best, max(edges, first, cost(depth - 1)))
    return best


for depth, runs in ((1, 4000), (2, 1500)):
    sample = [cost(depth) for _ in range(runs)]
    for p in (0.5, 0.55, 0.6):
        a = 0.0
        for _ in range(depth + 1):
            a = psi_a(p, a)
        seen = sum(c <= p for c in sample) / runs
        assert abs(seen - a) < 4.5 * math.sqrt(a * (1 - a) / runs), (depth, p, seen, a)
        print(f"Theorem A, depth {depth}, p={p}: recursion {a:.4f}, simulation {seen:.4f}")

rng = np.random.default_rng(11)


def block(n, p, beta, runs):
    """Estimate Phi_p(beta) on a block with n vertices and fibres {2i, 2i+1}."""
    hits = 0
    for _ in range(runs):
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        # Multigraph version of G(n,p), which has slightly fewer distinct edges.
        k = rng.binomial(n * (n - 1) // 2, p)
        for x, y in zip(rng.integers(0, n, k).tolist(), rng.integers(0, n, k).tolist()):
            if x // 2 != y // 2:
                parent[find(x)] = find(y)
        for i in np.flatnonzero(rng.random(n // 2) < beta).tolist():
            if i:
                parent[find(2 * i)] = find(2 * i + 1)
        hits += find(0) == find(1)
    return hits / runs


n = 46 * m
p0 = 3 / (4 * n)
low = 1 - (1 - p0) * (1 - 3 / n) ** (m - 1)
r = n * p0 * (1 + low)
assert p0 * r / (1 - r) < 3 / n
high = block(n, p0, 1 - (1 - p0) * 0.95 ** (m - 1), 600)
print(f"Theorem B, N={n // 2}: low bound {p0 * r / (1 - r):.6f} < {3 / n:.6f}, high value {high:.3f} (needed > 0.05)")
assert high > 0.05
print("all checks passed")
