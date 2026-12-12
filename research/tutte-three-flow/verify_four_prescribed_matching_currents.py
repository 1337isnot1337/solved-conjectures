#!/usr/bin/env python3
"""Certify the four-pair cut lemma by checking exact integer contradictions.

SciPy proposes dual vectors. Every discarded intersection is checked with
Python integers. A numerical error may stop the replay or increase its work.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm

import numpy as np
from scipy.optimize import linprog


PAIRS = tuple((i, i + 1) for i in range(0, 8, 2))
EDGES = tuple(combinations(range(8), 2))
FULL = (1 << 8) - 1
SHORES = range(1, 1 << 7)
SIGNS = tuple(
    tuple((-1) ** ((i & 1) ^ ((m >> (i // 2)) & 1)) for i in range(8))
    for m in range(8)
)


def cut(shore):
    return tuple(((shore >> u) ^ (shore >> v)) & 1 for u, v in EDGES)


def physical_lower_bound(shore):
    matching_load = sum(((shore >> u) ^ (shore >> v)) & 1 for u, v in PAIRS)
    return 4 + (shore.bit_count() & 1) - matching_load


def threshold(shore, signs):
    imbalance = sum(sign for i, sign in enumerate(signs) if (shore >> i) & 1)
    return 2 * abs(imbalance) - 2


def prepare_tests():
    """A smaller upper bound excludes all profiles with larger thresholds."""
    tests = set()
    for shore in SHORES:
        for signs in SIGNS:
            bound = threshold(shore, signs)
            if bound >= physical_lower_bound(shore):
                tests.add((shore, bound))
    tests = sorted(tests)
    coverage = [
        sum(1 << j for j, signs in enumerate(SIGNS) if bound <= threshold(shore, signs))
        for shore, bound in tests
    ]
    return tests, coverage


def symmetry_table(tests):
    indexes = {test: i for i, test in enumerate(tests)}
    maps = []
    for perm in permutations(range(4)):
        for flips in product(range(2), repeat=4):
            sites = [2 * perm[i // 2] + ((i & 1) ^ flips[i // 2]) for i in range(8)]
            images = []
            for shore, bound in tests:
                image = sum(1 << sites[i] for i in range(8) if (shore >> i) & 1)
                images.append(indexes[min(image, image ^ FULL), bound])
            maps.append(images)
    return np.array(maps)


def base_constraints():
    """Rows have the form a*x <= b, with x >= 0 imposed separately."""
    rows = []
    for site in range(8):
        star = cut(1 << site)
        rows.append((star, 4))
        rows.append((tuple(-c for c in star), -4))
    for shore in SHORES:
        rows.append((tuple(-c for c in cut(shore)), -physical_lower_bound(shore)))
    return rows


def incompatible_core(base, tests, selected):
    extra = [(cut(tests[q][0]), tests[q][1]) for q in selected]
    rows = base + extra
    a = np.array([row for row, rhs in rows])
    b = np.array([rhs for row, rhs in rows])
    # Minimize a common nonnegative slack on the proposed witness cuts.
    slack = [0] * len(base) + [-1] * len(extra)
    result = linprog([0] * len(EDGES) + [1], A_ub=np.column_stack((a, slack)),
                     b_ub=b, bounds=(0, None), method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    if result.fun < 1e-8:
        return None  # Explore the branch even if a conflict went undetected.

    fractions = [Fraction(float(-y)).limit_denominator(100000)
                 for y in result.ineqlin.marginals]
    denominator = lcm(*(y.denominator for y in fractions))
    weights = [int(y * denominator) for y in fractions]
    active = [(w, row, rhs) for w, (row, rhs) in zip(weights, rows) if w]
    if any(w < 0 for w, _, _ in active):
        raise ArithmeticError("Negative certificate multiplier")
    for e in range(len(EDGES)):
        if sum(w * row[e] for w, row, _ in active) < 0:
            raise ArithmeticError("Negative coefficient in the summed inequality")
    if sum(w * rhs for w, _, rhs in active) >= 0:
        raise ArithmeticError("The summed right-hand side must be negative")
    return tuple(q for q, w in zip(selected, weights[len(base):]) if w)


def main():
    base = base_constraints()
    tests, coverage = prepare_tests()
    maps = symmetry_table(tests)
    options = [[q for q, covered in enumerate(coverage) if (covered >> j) & 1]
               for j in range(8)]
    if len(tests) != 96 or any(len(choices) != 38 for choices in options):
        raise ArithmeticError("The witness family has changed")
    seen = set()
    conflicts = [set() for _ in range(9)]
    certificates = 0

    def orbit(selected):
        if not selected:
            return {()}
        return {tuple(sorted(image)) for image in maps[:, list(selected)]}

    def search(selected, covered):
        nonlocal certificates
        for size in range(1, len(selected) + 1):
            if any(subset in conflicts[size] for subset in combinations(selected, size)):
                return
        representative = min(orbit(selected))
        if representative in seen:
            return
        seen.add(representative)
        core = incompatible_core(base, tests, selected)
        if core is not None:
            if not core:
                raise ArithmeticError("Inconsistent base constraints")
            conflicts[len(core)].update(orbit(core))
            certificates += 1
            return
        if covered == FULL:
            raise AssertionError(f"Unexcluded simultaneous obstruction {selected}")
        missing = next(j for j in range(8) if not (covered >> j) & 1)
        for q in options[missing]:
            search(tuple(sorted((*selected, q))), covered | coverage[q])

    search((), 0)
    print(f"{len(tests)} witness inequalities, {len(seen)} symmetry representatives, "
          f"{certificates} exact integer contradictions; no simultaneous obstruction.")


if __name__ == "__main__":
    main()
