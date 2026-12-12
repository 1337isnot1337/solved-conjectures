"""Exact finite controls for CONE-EXPANSION.md. Run with Python 3."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd


def sq(x, y):
    return sum((u - v) ** 2 for u, v in zip(x, y))


def axis_and_carrier(y, z):
    a, b = (v - u for u, v in zip(y, z))
    c = sq(z, (0, 0)) - sq(y, (0, 0))
    normal = (2 * a, 2 * b, c)
    sign = 1 if (a, b) > (0, 0) else -1
    key = tuple(sign * v // gcd(*normal) for v in normal)
    return key, key[1] * y[0] - key[0] * y[1]


def classes(points):
    full = []
    for x in points:
        circles = defaultdict(list)
        for y in points:
            if y != x:
                circles[sq(x, y)].append(y)
        if any(len(row) > 3 for row in circles.values()):
            return None
        full.extend((x, row) for row in circles.values() if len(row) == 3)
    return full


def incidence_controls():
    grid = tuple(product(range(3), repeat=2))
    nontrivial = full_sets = incidences = 0
    for mask in range(1, 1 << len(grid)):
        sites = [x for i, x in enumerate(grid) if mask >> i & 1]
        rows = classes(sites)
        if not rows:
            continue
        full_sets += 1
        for cm in range(1, 1 << len(sites)):
            targets = {x for i, x in enumerate(sites) if cm >> i & 1}
            # Here the pin set contains precisely the pins of full classes.
            active = defaultdict(Counter)
            all_in = 0
            for x, row in rows:
                all_in += int(targets.issuperset(row))
                for y, z in combinations(targets.intersection(row), 2):
                    key, carrier = axis_and_carrier(y, z)
                    assert key[0] * x[0] + key[1] * x[1] == key[2]
                    active[key][carrier] += 1
            count = sum(sum(c.values()) - max(c.values()) for c in active.values())
            brute = min(
                sum(sum(c.values()) - c[h] for c, h in zip(active.values(), hs))
                for hs in product(*(c.keys() for c in active.values()))
            )
            assert count == brute <= len(targets) * len({x for x, _ in rows})
            assert 3 * all_in <= sum(sum(c.values()) for c in active.values())
            nontrivial += count > 0
            incidences += 1
    assert nontrivial > 0
    print("full-class grids", full_sets, "target tests", incidences,
          "positive residuals", nontrivial)


def rank_controls():
    examples = edges = 0
    for second in permutations(range(7)):
        # First order is 0,...,6. Violations are inversions of the second.
        bad = [(i, j) for i, j in combinations(range(7), 2) if second[i] > second[j]]
        degrees = Counter(v for e in bad for v in e)
        for i, j in bad:
            assert j - i + 1 <= degrees[i] + degrees[j]
            for size in range(max(degrees[i], degrees[j]), 8):
                assert j // size - i // size < 5
            edges += 1
        examples += 1
    print("orders", examples, "inversions", edges)


def neighborhood_controls():
    # Exact tests of padding, nesting, and the common core for a long unary chain.
    scale = 1024
    layers = 16
    core = {(0, 0), (1, 2), (-2, 1), (3, -2), (2, 5), (-4, -1), (7, 3)}
    rings = [
        {(u * scale**j, v * scale**j) for u, v in ((3, 4), (-4, 3), (-3, -4))}
        for j in range(1, layers + 1)
    ]
    sites = core.union(*rings)
    rows = classes(sites)
    assert rows is not None
    assert sum(x == (0, 0) for x, _ in rows) == layers

    def cell(j):
        side = 256 * scale**j
        left = -Q(scale // 2, scale - 1) * side
        inside = {x for x in sites if all(left <= v < left + side for v in x)}
        return side, left, inside

    checks = mates = 0
    for j, ring in enumerate(rings, 1):
        side, left, big = cell(j)
        small_side, small_left, small = cell(j - 1)
        assert side == small_side * scale
        assert small_left - left == (scale // 2) * small_side
        assert big - small == ring and core <= small
        for y in ring:
            # The centered mass quantile uses seven sites, including the center.
            r2 = sorted(sq(y, z) for z in sites)[6]
            assert 32**2 * r2 <= side**2 < 64**2 * r2
            for v in y:
                assert min(v - left, left + side - v) ** 2 >= 16 * r2
            assert min(sq(x, y) for x in small) > 2 * small_side**2
            for x in small:
                orbit = {z for z in sites if sq(x, z) == sq(x, y)}
                assert orbit <= big - small
                checks += 1
                mates += len(orbit) - 1
    print("nested squares", layers, "pin-base tests", checks, "extra mates", mates)

    tests = 0
    for points in (sites, set(product(range(5), repeat=2))):
        for k in range(2, len(points) + 1):
            r2 = {x: sorted(sq(x, y) for y in points)[k - 1] for x in points}
            covered = Counter()
            reverse = Counter()
            for x in sorted(points, key=lambda v: (-r2[v], v)):
                disk = [y for y in points if sq(x, y) <= r2[x]]
                reverse.update(disk)
                if not covered[x]:
                    covered.update(disk)
            assert len(covered) == len(points)
            assert max(covered.values()) <= 6
            max_disk = max(sum(sq(x, y) <= r2[x] for y in points) for x in points)
            assert max(reverse.values()) <= 1 + 8 * max_disk
            tests += 1
    print("cover and reverse-neighborhood tests", tests)


def power_controls():
    # Exponents of F. Strict margins absorb constants as F tends to infinity.
    beta, h, gamma, d, theta = -4, -20, -120, -66, -24
    assert -2 * h + d < theta                     # light children
    assert -2 * h + gamma - d == -14            # branching sites
    assert 1 + Q(theta, 3) == -7                # unary groups
    assert h - Q(gamma, 10) < -1                # record ball fits the union
    assert -2 * (gamma - 5) < 360               # transport of bad pairs
    relative = -360 - beta - 2 * gamma
    assert relative == -116
    sigma = -12
    assert relative - sigma < -100
    assert 1 + Q(sigma, 3) == -3
    assert 360 + gamma + sigma > 0
    assert Q(2, 3) * Q(989, 1000) > Q(102, 100) * Q(64, 100) + Q(1, 1000)
    for p in (Q(64, 100), Q(1)):
        assert 2 * (p - Q(11, 1000)) / 3 > (102 * p + Q(1, 10)) / 202
    # Logarithmic hull rate with only a global quadratic bound.
    assert Q(-24 - 1, 3) + 1 == Q(-22, 3)
    assert Q(-800, 4000) == Q(-1, 5)
    raw = -1 - 800 - beta
    assert raw == -797 and raw - 2 * (gamma - 1) == -555
    assert Q(raw, 3) - 2 * (gamma - 1) < -20
    assert max(-1, -2 * (gamma - 5) - 800) < Q(-800, 1600)
    print("exponent and swap inequalities passed")


if __name__ == "__main__":
    incidence_controls()
    rank_controls()
    neighborhood_controls()
    power_controls()
