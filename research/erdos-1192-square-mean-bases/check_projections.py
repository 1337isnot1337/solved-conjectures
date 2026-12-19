"""Exact finite checks for ADAPTIVE.md. Standard library, no network access."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random


def square_sum(c):
    return sum(x * x for x in c.values())


def group_example():
    # Seed in C2 x C7. The three classes have sumset C7.
    color = [1, 2, 0, 1, 0, 0, 2]
    assert {(a + b + c) % 7 for a, b, c in product(range(7), repeat=3)
            if (color[a], color[b], color[c]) == (0, 1, 2)} == set(range(7))
    mod = (2, 7, 2, 2, 2, 3, 3, 3)
    n = prod(mod)
    points = []
    for u, v, x, y in product(range(2), range(7), range(2), range(3)):
        a, b = [0] * 3, [0] * 3
        j = color[v]
        a[j], b[j] = x, y
        if u == 0:
            b[(j + 1) % 3] = x
        else:
            a[(j + 1) % 3], a[(j + 2) % 3] = divmod(y, 2)
        points.append((u, v, *a, *b))
    assert len(set(points)) == len(points) == 84

    def add(a, b):
        return tuple((x + y) % m for x, y, m in zip(a, b, mod))

    def project(a, mask):
        return a[:2] + (a[2:5] if mask & 1 else ()) + (a[5:] if mask & 2 else ())

    sums = Counter()
    decoded = [set(), set()]
    for a, b in product(points, repeat=2):
        pair = add(a, b)
        for c in points:
            total = add(pair, c)
            sums[total] += 1
            if a[0] == b[0] == c[0] and len({color[v[1]] for v in (a, b, c)}) == 3:
                decoded[a[0]].add(total)
    assert len(sums) == n and sum(sums.values()) == len(points) ** 3
    assert [len(d) for d in decoded] == [n // 2] * 2 and decoded[0].isdisjoint(decoded[1])

    # A reversed first step leaves one continuation. The required
    # product in (2) therefore forces all three seeds to use the same bit.
    spectral2, spectral6 = {}, {}
    lhs = Fraction()
    for mask, leaves in enumerate((6, 3, 2, 1)):
        fibers = Counter(project(a, mask) for a in points)
        for a in points:
            size = fibers[project(a, mask)]
            assert size == (1 if (mask, a[0]) in [(1, 1), (2, 0)] else leaves)
        lhs += Fraction(square_sum(fibers), leaves) ** 3
        projected = Counter()
        for g, mult in sums.items():
            projected[project(g, mask)] += mult
        # Character sums on exact supports by subset inversion of Parseval.
        d = n // leaves ** 3
        for values, counts in [(spectral2, fibers), (spectral6, projected)]:
            values[mask] = d * square_sum(counts) - sum(
                v for k, v in values.items() if k & mask == k)
            assert values[mask] >= 0
        assert spectral2[mask] ** 3 <= d ** 2 * spectral6[mask]
    energy = square_sum(sums)
    assert sum(spectral6.values()) == n * energy
    factor = (Fraction(5, 4) * Fraction(10, 9)) ** 3
    assert 3 * n <= lhs <= factor * energy
    print(f"Group of order {n}, two orders covering {n // 2} targets each, "
          f"energy {energy}, weighted sum {lhs}")


def integer_example(points, x, b, s, dmax, r):
    assert b * dmax ** (2 * s) <= x and max(points) <= x
    sums = Counter({0: 1})
    for _ in range(r):
        next_sums = Counter()
        for a in points:
            for t, mult in sums.items():
                next_sums[t + a] += mult
        sums = next_sums
    energy = square_sum(sums)
    power2, power2r = {}, {}
    weighted = 0
    for d in range(1, dmax + 1):
        q = b * d ** s
        coinc = square_sum(Counter(t % q for t in points))
        weighted += q * coinc ** r
        counts = Counter()
        for t, mult in sums.items():
            counts[t % q] += mult
        for values, moment in [(power2, coinc), (power2r, square_sum(counts))]:
            values[d] = q * moment - sum(v for e, v in values.items() if d % e == 0)
            assert values[d] >= 0
        assert power2[d] ** r <= q ** (r - 1) * power2r[d]
    # zeta(s alpha) <= 1 + integral_1^infty t^(-s alpha) dt.
    constant = 1 + Fraction(r, s * (r - 1) - r)
    assert weighted <= constant ** r * sum(power2r.values())
    assert sum(power2r.values()) <= (1 + 13 * r) * x * energy


def main():
    group_example()
    rng = Random(1192)
    count = 0
    for r, s, b in product((3, 4), (2, 3), (1, 2, 6, 12)):
        dmax = 6
        x = b * dmax ** (2 * s)
        for points in ([0, x], list(range(0, x + 1, x // 12)),
                       rng.sample(range(x + 1), 14), list(range(21))):
            integer_example(points, x, b, s, dmax, r)
            count += 1
    print(f"{count} integer fixtures passed")


if __name__ == "__main__":
    main()
