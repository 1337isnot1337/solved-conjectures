"""Exact checks for the local exchange rate in Erdős #36."""

import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_real_exchange_cutoff import corr, exchange, require, slope

A = list(map(int, "111110001000000001100111101011101001001110"))
L = len(A)
K = [-13, -12, 2, 3, 5, 7, 8, 9, 10, 11, 12]


def repeat(x, q):
    return [v for v in x for _ in range(q)]


def sum_vectors(x, y):
    return [a + b for a, b in zip(x, y, strict=True)]


def norm(x):
    return sum(map(abs, x))


def check_example():
    require(L == 42 and sum(A) == 21, "balance")
    counts = {j: corr(A, [1 - i for i in A], j) for j in range(-L, L + 1)}
    require(max(counts.values()) == 10, "peak")
    require([j for j, c in counts.items() if c == 10] == K, "contacts")
    for i, c in enumerate(A):
        require(
            any(0 <= (h := i + (2 * c - 1) * k) < L and A[h] != c for k in K),
            "endpoint coverage",
        )
    v = [exchange(A, j) for j in (1, 2, 3)]
    require([norm(z) for z in v] == [34, 38, 38], "column sizes")
    require(all(z[0] == 0 for z in v), "fixed first cell mean")
    for k, wanted in ((5, [-3, 1, 2]), (9, [2, 2, -1])):
        require([slope(A, k, z) for z in v] == wanted, "supporting slopes")
    jumps = [r - l for l, r in itertools.pairwise(A)]
    losses = []
    for k in K:
        d1, d2 = (10 - counts[k + s] for s in (-1, 1))
        d = min(d1, d2)
        t = corr(jumps, jumps, k)
        require(slope(A, k, v[0]) == t - d1 - d2, "jump identity")
        losses.append(
            3 * slope(A, k, v[2]) + max(t - 3 * (d1 + d2), t - 9 * d, -18 * d)
        )
    require(losses == [-9, -18, -6, -60, -1, -6, -3, -1, -3, -17, -18], "loss")


def check_amplitudes():
    # At h=r/24 use the original exchange definition on 24 subcells.
    gap = {(k, e): [] for k in range(-L, L + 1) for e in range(-2, 3)}
    q = 24
    a = repeat(A, q)
    for r in range(4):
        u, v = exchange(a, r), exchange(a, 3 * q)
        move = [q * x + r * y for x, y in zip(u, v, strict=True)]
        f = [3 * q * x + y for x, y in zip(a, move, strict=True)]
        g = [3 * q - x for x in f]
        require(min(f) >= 0 and min(g) >= 0 and sum(move) == 0, "box and mass")
        require(norm(move) == 24 * r * 3 * q, "size")
        for (k, e), samples in gap.items():
            samples.append(
                10 * 9 * q**3 - r * q**2 + 2 * r**3 - corr(f, g, k * q + e * r)
            )
    for a0, a1, a2, a3 in gap.values():
        bernstein = (
            6 * a0,
            -5 * a0 + 18 * a1 - 9 * a2 + 2 * a3,
            2 * a0 - 9 * a1 + 18 * a2 - 5 * a3,
            6 * a3,
        )
        require(min(bernstein) >= 0, "cubic coefficients")
    require(gap[9, -1] == [0] * 4, "equality lag")
    return len(gap)


def fine_exchange(a, q, weights):
    f = repeat(a, q)
    v = [0] * len(f)
    for j, width, w in weights:
        v = sum_vectors(v, [w * x for x in exchange(f, q * j + width)])
    return f, v


def check_strips():
    # Exercise all null sides, including adjacent null columns and the far end.
    # Simultaneously use both widths on every available side.
    words = sides = nonzero = mixed = 0
    for n in range(1, 5):
        for red in itertools.combinations(range(2 * n), n):
            a = [int(i in red) for i in range(2 * n)]
            cols = [exchange(a, s) for s in range(len(a) + 1)]
            atoms = []
            left, right = [0] * len(a), [0] * len(a)
            for j, col in enumerate(cols):
                if any(col):
                    continue
                for sign in (-1, 1):
                    b = j + sign
                    if not 0 <= b <= len(a) or not any(cols[b]):
                        continue
                    sides += 1
                    nonzero += int(j > 0)
                    for i, c in enumerate(a):
                        l, r = i - sign * b, i + sign * b
                        if 0 <= l < len(a):
                            left[i] += a[l] - c
                        if 0 <= r < len(a):
                            right[i] += a[r] - c
                    atoms.extend([(j, sign, 1), (j, 2 * sign, 2)])
            words += 1
            mixed += int(len(atoms) > 2)
            fine, v = fine_exchange(a, 16, atoms)
            sparse, z = fine_exchange(a, 24, atoms)
            # Clip the second width from two to one. Its excess becomes
            # two copies of the unit-width column on that side.
            first = [(j, y, w) for j, y, w in atoms if abs(y) == 1]
            _, single = fine_exchange(a, 16, first)
            clipped = [3 * x for x in single]
            replacement = [2 * x for x in single]
            moved = [2 * (x + y) for x, y in zip(left, right, strict=True)]
            require(norm(v) == norm(clipped) + norm(moved), "clipped size")

            require(
                norm(v) == norm(z) == 5 * (norm(left) + norm(right)), "additive size"
            )
            peak = max(map(abs, v))
            require(peak == 3 * max(map(abs, left + right)), "strip heights")
            for k in range(1 - len(a), len(a)):
                for h in range(-5, 6):
                    j, b = 16 * k + h, 24 * k + h
                    require(slope(fine, j, v) == slope(sparse, b, z), "linear scaling")
                    require(corr(v, v, j) == corr(z, z, b), "quadratic scaling")
                    if abs(h) <= 1:
                        require(
                            slope(fine, j, v)
                            == slope(fine, j, clipped) + slope(a, k, moved),
                            "clipped linear term",
                        )
                    if abs(h) >= 2:
                        near = k * 16 + (1 if h > 0 else -1)
                        require(
                            slope(fine, j, clipped) == slope(fine, near, clipped),
                            "constant tail",
                        )
                    if abs(h) >= 4:
                        require(
                            slope(fine, j, v)
                            == slope(fine, j, clipped) + slope(fine, j, replacement),
                            "interior transfer",
                        )
                        require(corr(v, v, j) == 0, "support")
                require(
                    slope(fine, 16 * k + 4, v) == slope(fine, 16 * k + 12, v), "gap"
                )
    return words, sides, nonzero, mixed


def check_grid():
    # Interpolate simultaneously at the selected lags, including interior nodes.
    count = 0
    q = 12
    for a in (A, [0, 1] * 3, [0, 0, 1, 1, 0, 1]):
        f = repeat(a, q)
        for h in (0, 3, 6):
            nodes = sorted({0, h, q - h, q})
            for j in range(min(len(a), 5)):
                grid = [q * j + d for d in nodes]
                for l, r in itertools.pairwise(grid):
                    x, y = exchange(f, l), exchange(f, r)
                    for b in range(l + 1, r):
                        z = exchange(f, b)
                        require(
                            (r - l) * norm(z) == (r - b) * norm(x) + (b - l) * norm(y),
                            "size",
                        )
                        diff = [
                            (r - l) * i - (r - b) * p - (b - l) * t
                            for i, p, t in zip(z, x, y, strict=True)
                        ]
                        for k in (-2, -1, 1, 2):
                            for d in nodes[:-1]:
                                require(
                                    slope(f, q * k + d, diff) == 0, "sampled slopes"
                                )
                                count += 1
    return count


if __name__ == "__main__":
    check_example()
    print("Exact example and cubic bounds:", check_amplitudes(), "lag families")
    print("Words, sides, nonzero-root sides, multi-side words:", check_strips())
    print("Sampled projection checks:", check_grid())
