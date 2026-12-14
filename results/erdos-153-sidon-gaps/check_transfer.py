"""Exact small checks for the order-three concentration bound. Standard library only."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def verify(moduli, source, target, host, period, deltas, radii):
    """Points are tuples in a direct product. A period of zero means integers."""
    n = len(source)
    group_order = prod(moduli)
    assert n == len(set(source)) == len(target) == len(set(target))
    assert set(source) <= set(host)
    assert len({a + b for i, a in enumerate(target) for b in target[i:]}) == n * (n + 1) // 2

    def plus(x, y, sign=1):
        return tuple((a + sign * b) % p for a, b, p in zip(x, y, moduli, strict=True))

    def reduce_target(x):
        return x % period if period else x

    def norm(x):
        return min(abs(reduce_target(x)), abs(reduce_target(-x)))

    # Uniform host weight. Its squared Fourier bound is k - 1 + missing.
    host_diff = {plus(x, y, -1) for x in host for y in host if x != y}
    k = len(host)
    assert len(host_diff) == k * (k - 1)
    missing = group_order - 1 - len(host_diff)
    eta_sq = F(k - 1 + missing, n * n)
    zero = (0,) * len(moduli)

    # Histogram of source and target quadruple differences, retaining multiplicities.
    pairs = Counter((plus(source[i], source[j]), reduce_target(target[i] + target[j]))
                    for i, j in product(range(n), repeat=2))
    quad = Counter()
    for (g1, t1), c1 in pairs.items():
        for (g2, t2), c2 in pairs.items():
            quad[plus(g1, g2, -1), reduce_target(t1 - t2)] += c1 * c2
    assert sum(quad.values()) == n**4
    eg = sum(c for (g, t), c in quad.items() if g == zero)
    ey = sum(c for (g, t), c in quad.items() if t == 0)
    scale = F(group_order * eg, n**4)
    energy = F(ey, n**2)
    mass = F(k, n)

    # Count sextuples independently by matching the two source triple totals.
    triples = Counter()
    for i, j, b in product(range(n), repeat=3):
        g = plus(plus(source[i], source[j]), source[b])
        t = reduce_target(target[i] + target[j] + target[b])
        triples[g, t] += 1
    defects = Counter()
    for (g, t), c in triples.items():
        for (g2, t2), d in triples.items():
            if g == g2:
                defects[norm(t - t2)] += c * d
    total = sum(defects.values())
    assert n**6 <= group_order * total and total <= n * n * eg

    counts = Counter()
    for delta in deltas:
        bad = sum(c for t, c in defects.items() if t > delta)
        beta = F(group_order * bad, n**6)
        for h in radii:
            length = 2 * (h + delta)

            # W multiplied by length. This also tests short periods with wrap.
            weight = Counter()
            for d in range(1 - length, length):
                weight[reduce_target(d)] += length - abs(d)
            assert sum(weight.values()) == length * length
            weighted = [(g, c * weight[t]) for (g, t), c in quad.items() if weight[t]]
            trivial = F(k * sum(c for g, c in weighted), n**5 * length)
            assert trivial <= mass * energy * length / n**2
            per_base = [sum(c for g, c in weighted if plus(b, g) in host)
                        for b in source]
            for low in sorted(target):
                indices = [i for i, a in enumerate(target) if low <= a <= low + h]
                m = len(indices)
                frac = F(m, n)
                value = F(group_order * sum(per_base[i] for i in indices),
                          m * n**5 * length)
                assert 2 * value >= frac - beta / frac
                counts["lower"] += 1
                if period and period < length:
                    assert 2 * mass * energy * length >= n**2
                    counts["short period"] += 1
                else:
                    assert (value - trivial)**2 <= eta_sq * scale**2
                    counts["Fourier"] += 1
                counts["inexact" if bad else "exact"] += 1
    return total, defects[0], counts


def main():
    # A cyclic perfect difference set, with a nonconsecutive choice of lifts.
    c = [(a,) for a in (0, 1, 4, 14, 16)]
    y = [0, 43, 25, 14, 79]
    examples = [((21,), c, y, set(c), p) for p in [0, 21, 4]]
    examples.append(((21,), c, [y[1], y[0], *y[2:]], set(c), 21))

    # A parabola in a noncyclic group. Both coordinates are small enough that
    # equality of three-term sums in the group gives equality over the integers.
    p = 53
    host = {(x, x*x % p) for x in range(p)}
    x = sorted((i, j) for i, j in host if 3 * max(i, j) < p)
    assert (4, 16) in x  # 0 + 3 + 3 and 1 + 1 + 4 give the same coordinate sums.
    a = [p*i + j for i, j in x]
    examples.append(((p, p), x, a, host, 0))
    examples.append(((p, p), x, [a[1], a[0], *a[2:]], host, 0))
    checks = Counter()
    relations = []
    for entry in examples:
        total, exact, counts = verify(*entry, deltas=(0, 1, 5), radii=(1, 2, 6, 13))
        checks.update(counts)
        relations.append((total, exact))
    assert relations[1][0] == relations[1][1] and relations[3][0] > relations[3][1]
    assert relations[4][0] == relations[4][1] and relations[5][0] > relations[5][1]
    print("source relations and exactly preserved", relations)
    print("checks", dict(sorted(checks.items())))


if __name__ == "__main__":
    main()
