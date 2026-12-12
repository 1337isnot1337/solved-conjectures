"""Exact checks for matching-period concentration, affine pins and the dual minor."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import lcm

from verify_six_flow_matching_repair import circulate, circulation_basis
from verify_matching_switch_wires import rank5


def check_power_bound(factors, upper):
    degree = lcm(*(power.denominator for base, power in factors))
    value = Fraction(1)
    for base, power in factors:
        value *= Fraction(base) ** int(degree * power)
    assert value < upper ** degree


def check_rates():
    q = Fraction
    check_power_bound([(5, q(3, 100)), (3, q(1, 11)), (q(4, 3), q(1, 550)),
                       (4, -q(47, 300)), (150, q(1, 100)), (q(150, 149), q(149, 100))],
                      q(124, 125))
    check_power_bound([(5, q(1, 100) + q(1, 12) - q(1, 2) + q(1, 11)),
                       (18, q(1, 12)), (q(18, 17), q(17, 12))], q(5, 6))
    assert q(32, 5) ** 3 < q(101, 100) ** 3 * 4 ** 4
    bound = q(101, 100) * q(124, 125) ** 100 + q(1, 5) * q(5, 6) ** 100
    assert bound < q(46, 100)
    assert q(1, 100) + 6 * q(21, 25) ** 79 < q(11, 1000)
    assert 5 * q(124, 125) ** 500 < 1
    assert 5 * q(5, 6) ** 500 < 1
    surface = 20 * q(101, 100) * q(124, 125) ** 500 + q(5, 6) ** 500
    assert surface < q(37, 100)
    print("Exact entropy, rank-preservation and projective-line margins passed")


def check_hash_variance():
    weighted = {(a, b): 1 + (2*a+b) % 7 for a, b in product(range(5), repeat=2) if a or b}
    total = sum(weighted.values())
    largest = max(weighted.values())
    count = defaultdict(list)
    for a, b, c, d in product(range(5), repeat=4):
        bins = Counter()
        for (x, y), wt in weighted.items():
            bins[((a*x+b*y) % 5, (c*x+d*y) % 5)] += wt
        for target in product(range(5), repeat=2):
            count[target].append(bins[target])
    for target, values in count.items():
        mean = Fraction(sum(values), len(values))
        assert mean == Fraction(total, 25)
        variance = sum((v - mean) ** 2 for v in values) / len(values)
        assert variance <= (4 if target == (0, 0) else 1) * largest * mean
        zero_weight = 3
        shifted = [v + zero_weight * (target == (0, 0)) for v in values]
        shifted_mean = Fraction(sum(shifted), len(shifted))
        assert shifted_mean == mean + zero_weight * (target == (0, 0))
        assert abs(shifted_mean - Fraction(total + zero_weight, 25)) <= zero_weight
        assert sum((v - shifted_mean) ** 2 for v in shifted) / len(shifted) == variance
    print("All 625 hashes satisfy the weighted bounds, including a deterministic zero trace")


def check_dual_minor():
    columns = [(0, 0, 1), (0, 1, 2)] + [(1, i, i*i) for i in range(5)]
    kernel = [(2*i - i*i, -i, -1, *(int(i == j) for j in range(1, 5)))
              for i in range(1, 5)]
    coordinate_forms = list(zip(*kernel))
    assert rank5(columns) == 3 and rank5(kernel) == 4
    for vector in kernel:
        assert all(sum(weight * point[h] for weight, point in zip(vector, columns)) % 5 == 0
                   for h in range(3))
    indices = range(len(columns))
    for size in range(len(columns) + 1):
        for selected in combinations(indices, size):
            dual_rank = size - 4 + rank5([coordinate_forms[i] for i in indices if i not in selected])
            assert dual_rank == rank5([columns[i] for i in selected])
    for i, j in combinations(range(1, len(columns)), 2):
        assert rank5([columns[0], columns[i], columns[j]]) == 3
    print("All 128 matroid dual ranks and the contracted six-point line passed")


def check_physical_pins():
    edges = [(u, u ^ mask) for u in range(8) for mask in (1, 2, 4) if u < (u ^ mask)]
    matching = [i for i, (u, v) in enumerate(edges) if u ^ v == 4]
    basis = circulation_basis(edges, 8)
    columns = list(zip(*basis))
    assert rank5([columns[i] for i in matching]) == len(basis) - 2
    tallies = defaultdict(Counter)
    for coeff in product(range(5), repeat=len(basis)):
        row = tuple(x % 5 for x in circulate(columns, coeff))
        zero = tuple(i for i, x in enumerate(row) if not x)
        if len(zero) > 2:
            continue
        free = [i for i in range(len(edges)) if i not in zero]
        mt = tuple(row[i] for i in matching)
        for h in range(3 - len(zero)):
            for more in combinations(free, h):
                indices = sorted(zero + more)
                pins = tuple((i, row[i]) for i in indices)
                tallies[pins][mt] += 1
    for pins, counts in tallies.items():
        j = len(pins)
        assert sum(counts.values()) ** 6 >= 4 ** (16 - 6*j)
        assert max(counts.values()) <= 3 ** 2 * Fraction(4, 3) ** (2*j // 4)
    print(f"All {len(tallies)} attained cube patterns with at most two pins satisfy both bounds")


if __name__ == "__main__":
    check_rates()
    check_hash_variance()
    check_dual_minor()
    check_physical_pins()
