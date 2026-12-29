"""Compare cyclic gap placements with exact arithmetic for alpha**2 = alpha + 1."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod

from verify_native_short_vector_lifting import evaluate, powers


BUDGET = 6
GAP = 7
PERIOD = 53


def coefficient_lists(length):
    return [row for row in product((-2, -1, 1, 2), repeat=length)
            if sum(a * a for a in row) <= BUDGET]


def gap_types():
    basis = powers((BUDGET - 1) * GAP + 1)
    # 3/2 < alpha < 5/3, and alpha**7 < 36 < alpha**8.
    a, b = basis[GAP]
    assert 3 * a + 5 * b < 3 * BUDGET**2
    a, b = basis[GAP + 1]
    assert 2 * a + 3 * b > 2 * BUDGET**2
    atoms = []
    for length in range(1, BUDGET + 1):
        rows = coefficient_lists(length)
        for gaps in product(range(1, GAP + 1), repeat=length - 1):
            sites = [0]
            for gap in gaps:
                sites.append(sites[-1] + gap)
            for row in rows:
                if evaluate(tuple(zip(sites, row)), basis) == (0, 0):
                    atoms.append((tuple(sites), row))
    return atoms


def placement_counts(atoms, period):
    counts = Counter()
    least = min(sum(a * a for a in row) for _, row in atoms)
    for t in range(1, BUDGET // least + 1):
        for multiset in combinations_with_replacement(range(len(atoms)), t):
            coefficients = tuple(sorted(a for i in multiset for a in atoms[i][1]))
            if sum(a * a for a in coefficients) > BUDGET:
                continue
            width = sum(atoms[i][0][-1] for i in multiset)
            top = period - width - t * GAP - 1
            if top < t - 1:
                continue
            stabilizer = prod(factorial(n) for n in Counter(multiset).values())
            placements = Fraction(period * factorial(t - 1) * comb(top, t - 1), stabilizer)
            assert placements.denominator == 1
            counts[coefficients] += int(placements)
    return counts


def check_leading_coefficients(atoms):
    basis = powers((BUDGET - 1) * GAP + 1)
    minimal = []
    for sites, row in atoms:
        terms = tuple(zip(sites, row))
        if all(evaluate(part, basis) != (0, 0)
               for size in range(1, len(terms)) for part in combinations(terms, size)):
            minimal.append(row)
    least = min(sum(a * a for a in row) for row in minimal)
    leading_by_size = []
    for t in range(1, BUDGET // least + 1):
        coeffs = Counter()
        for indices in combinations_with_replacement(range(len(minimal)), t):
            row = tuple(sorted(a for i in indices for a in minimal[i]))
            if sum(a * a for a in row) <= BUDGET:
                coeffs[row] += Fraction(1, prod(factorial(n) for n in Counter(indices).values()))
        leading_by_size.append(coeffs)
    bound = len(leading_by_size)
    values = [placement_counts(atoms, PERIOD + j) for j in range(bound + 1)]
    for row in values[0]:
        q = max(t for t, table in enumerate(leading_by_size, 1) if row in table)
        differences = [value[row] for value in values]
        for _ in range(q):
            differences = [b - a for a, b in zip(differences, differences[1:])]
        assert all(d == factorial(q) * leading_by_size[q - 1][row] for d in differences)
    return len(minimal)


def quotient_basis():
    basis = powers(PERIOD)
    a, b = map(sum, zip(*basis))
    modulus = abs(a * (a + b) - b * b)
    images = [(((a + b) * u - b * v) % modulus, (a * v - b * u) % modulus)
              for u, v in basis]
    return modulus, images


def signed_partials(length, images, modulus):
    for sites in combinations(range(PERIOD), length):
        for signs in product((-1, 1), repeat=length):
            residues = tuple(sum(a * images[i][j] for a, i in zip(signs, sites)) % modulus
                             for j in (0, 1))
            yield sites, signs.count(1), residues


def actual_counts(modulus, images):
    # Each sorted unit word splits uniquely after floor(length/2) occupied sites.
    tables = []
    for length in range(4):
        table = defaultdict(list)
        for sites, plus, residues in signed_partials(length, images, modulus):
            table[residues].append((sites, plus))
        tables.append(table)
    counts = Counter()
    for size in range(1, BUDGET + 1):
        left_size = size // 2
        for sites, plus, residues in signed_partials(left_size, images, modulus):
            opposite = tuple(-v % modulus for v in residues)
            for other, other_plus in tables[size - left_size].get(opposite, ()):
                if sites and sites[-1] >= other[0]:
                    continue
                nplus = plus + other_plus
                counts[(-1,) * (size - nplus) + (1,) * nplus] += 1
    # A coefficient of magnitude two leaves room for at most two unit entries.
    for i, residue in enumerate(images):
        for double in (-2, 2):
            target = tuple(-double * v % modulus for v in residue)
            for size in range(3):
                for sites, plus in tables[size].get(target, ()):
                    if i not in sites:
                        row = (double,) + (-1,) * (size - plus) + (1,) * plus
                        counts[tuple(sorted(row))] += 1
    return counts


def subset_collisions(counts, modulus, images, k):
    expected = comb(PERIOD, k)
    for r in range(1, k + 1):
        expected += comb(PERIOD - 2 * r, k - r) * counts[(-1,) * r + (1,) * r]
    multiplicities = Counter(tuple(sum(images[i][j] for i in sites) % modulus
                                   for j in (0, 1))
                             for sites in combinations(range(PERIOD), k))
    assert expected == sum(n * n for n in multiplicities.values())
    return expected, len(multiplicities)


if __name__ == '__main__':
    types = gap_types()
    predicted = placement_counts(types, PERIOD)
    minimal_count = check_leading_coefficients(types)
    mod, images = quotient_basis()
    observed = actual_counts(mod, images)
    assert observed == predicted
    assert any(sum(x * x for x in row) == BUDGET for row in predicted)
    pairs, classes = subset_collisions(predicted, mod, images, 3)
    print(f'{len(types)} gap types, {minimal_count} minimal types, {sum(observed.values())} nonzero native words.')
    print(f'All {len(predicted)} coefficient profiles and leading coefficients agree.')
    print(f'Three-site subsets give {pairs} ordered equal-image pairs across {classes} distinct classes.')
