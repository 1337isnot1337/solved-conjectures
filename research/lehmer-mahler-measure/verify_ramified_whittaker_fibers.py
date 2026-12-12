#!/usr/bin/env python3
"""Finite residue and shell checks for WF2, RW2–4 and PR1–9, using exact arithmetic."""

from collections import Counter, deque
from fractions import Fraction
from itertools import product


def determinant(matrix):
    a, b, c, d = matrix
    return a * d - b * c


def check_unit_fibers(p, character):
    gauss_squares = []
    for frequency in range(p):
        # Integer coefficients of the squared Gauss sum in powers of zeta_p.
        coefficients = Counter()
        for a, b in product(range(p), repeat=2):
            coefficients[frequency * (a - b) % p] += character[a] * character[b]
        assert len({coefficients[j] for j in range(1, p)}) == 1
        gauss_square = coefficients[0] - coefficients[1]
        assert gauss_square == (p if frequency else 0)
        gauss_squares.append(gauss_square)

    unit_norms = {a * a % p for a in range(1, p)}
    for eta in unit_norms:
        roots = [a for a in range(p) if a * a % p == eta]
        assert len(roots) == 2
        # Four free quaternion sums before the unitary five-variable Fourier scaling.
        amplitude_squared = Fraction(p**8 * gauss_squares[2 * roots[0] % p], p**5)
        for a, radical in product(roots, range(p)):
            # Q=x^2-p*y^2. Each permitted residue cell fills every next digit once.
            digits = {((a + p * j)**2 - p * radical**2 - eta) // p % p
                      for j in range(p)}
            assert len(digits) == p
        # Cancel the common lattice measure p^(-1/2) from the fiber and the seed.
        gram = amplitude_squared * len(roots) / (p**4 * Fraction(p - 1, p))
        assert amplitude_squared == p**4 and gram == Fraction(2 * p, p - 1)
    return len(unit_norms)


def check_fourier_on_cone(p, matrices, character):
    for t in range(p):
        targets = [(1, 0, 0, -t*t % p), (0, t*t % p, 1, 0)]
        if t == 0:
            targets.append((0, 0, 0, 0))
        for a, b, c, d in targets:
            for phase in range(1, p):
                # Transform the determinant phase directly at the chosen target.
                quaternion = Counter((phase * determinant(z) - d*z[0] + c*z[1]
                                      + b*z[2] - a*z[3]) % p for z in matrices)
                raw = [sum(character[s] * quaternion[(j - phase*s*s + 2*t*s) % p]
                           for s in range(p)) for j in range(p)]
                expected = Counter()
                center = t * pow(phase, -1, p)
                for s in range(p):
                    expected[phase * (s - center)**2 % p] += p**2 * character[s]
                # For prime p the sole rational relation is 1+zeta+...+zeta^(p-1)=0.
                assert len({raw[j] - expected[j] for j in range(p)}) == 1


def check_radical_fibers(p, matrices, character):
    det_counts = Counter(determinant(z) % p for z in matrices)
    rank_one = det_counts[0] - 1
    nonzero_slices = [det_counts[-t*t % p] for t in range(1, p)]
    assert rank_one == (p - 1) * (p + 1)**2
    assert set(nonzero_slices) == {p * (p**2 - 1)}
    # For eta=-p, the zero five-coordinate residue has y^2=1 in the first shell.
    radical_roots = [y for y in range(1, p) if y*y % p == 1]
    assert len(radical_roots) == 2
    for y, scalar_digit in product(radical_roots, range(p)):
        digits = {((p * scalar_digit)**2 - p * (y + p*j)**2 + p) // p**2 % p
                  for j in range(p)}
        assert len(digits) == p  # each permitted radical cell fills the third digit
    assert all(y*y % p for y in range(1, p))  # no primitive such cell at deeper shells

    origin_phases = []
    for phase in range(1, p):
        coefficients = Counter()
        for s in range(p):
            coefficients[phase*s*s % p] += character[s]
        origin_phases.append(len({coefficients[j] for j in range(p)}) > 1)
    assert any(origin_phases) == (p % 4 == 1)
    if p % 4 == 3:
        return "zero radical row"

    # Finite Dirichlet problem from the measured slice counts; eliminate the last
    # unknown successively. The exact limiting root is bracketed using only rationals.
    weight = Fraction(sum(nonzero_slices), (p - 1)**2)
    diagonal = rank_one + weight * (1 + Fraction(1, p**2))
    off = weight / p
    pivot = diagonal
    for _ in range(12):
        pivot = diagonal - off**2 / pivot
    minimum = 2 + rank_one + weight - off**2 / pivot
    root_lower = (p**3 + 2*p**2 + 1 - minimum) / (p + 1)
    root_upper = root_lower + Fraction(1, 10**35)
    root_sum = p**2 + p - 1 + Fraction(1, p)
    assert 0 < root_lower < root_upper < 1
    assert root_lower**2 - root_sum * root_lower + 1 > 0
    assert root_upper**2 - root_sum * root_upper + 1 < 0
    return f"radical/unit ratio {float(2/minimum):.10g} (RW2 root bracketed)"


def check_radical_phase_mean(p, character):
    # Sum over the nonzero incoming phases and use additive orthogonality.
    squared_sum = sum(character[a] * character[b] *
                      (p - 1 if (a*a - b*b) % p == 0 else -1)
                      for a, b in product(range(p), repeat=2))
    mean_normalized = Fraction(squared_sum, p * (p - 1))
    assert mean_normalized == (2 if p % 4 == 1 else 0)


def finite_radical_profile(q, depth):
    # Dirichlet end at depth+1. Ratios satisfy u_j/u_(j-1) =
    # 1/(q^2+q-1+1/q - u_(j+1)/u_j); the starting value is u_0=1.
    coefficient = q*q + q - 1 + Fraction(1, q)
    ratio = Fraction()
    ratios = []
    for _ in range(depth):
        ratio = 1 / (coefficient - ratio)
        assert 0 < ratio < Fraction(1, q*q)
        ratios.append(ratio)
    values = [Fraction(1)]
    for ratio in reversed(ratios):
        values.append(values[-1] * ratio / (q*q))
    values.append(Fraction())
    weights = [left - right for left, right in zip(values, values[1:])]
    assert sum(weights) == 1
    for j, weight in enumerate(weights):
        assert 0 < q**(3*j) * weight <= Fraction(1, q**j)
    return weights


def check_joint_radical_truncation():
    primes = (5, 13)
    profiles = [finite_radical_profile(q, 5) for q in primes]
    target = Fraction()
    retained = 0
    for i, j in product(range(6), repeat=2):
        if primes[0]**i * primes[1]**j <= 65:
            retained += 1
            target += profiles[0][i] * profiles[1][j]
    assert retained == 5 and Fraction(9999999, 10000000) < target < 1
    # The factor relating the integer second rank to the common rank scale
    # must include both the primitive ideal and each radical constant line.
    full_rank = 1
    rank_coefficient = 1
    for q in primes:
        full_rank *= q*q * (q*q + 1) // 2
        rank_coefficient *= (q*q + 1) // 2
    assert full_rank == 65**2 * rank_coefficient
    print(f"Joint 5,13 radical test: {retained}/36 depth pairs, "
          f"target value {float(target):.12f}, rank coefficient {rank_coefficient}")


def check_even_permutation_orbit(q):
    # Take Q=xy+a^2+bc. Three coordinate generators of each additive
    # unipotent suffice over the prime fields used here.
    first = (1, 1, 0, 0, 0)
    seen = {first}
    pending = deque([first])
    while pending:
        x, y, a, b, c = pending.popleft()
        images = (
            (x-2*a-y, y, a+y, b, c), (x-c, y, a, b+y, c),
            (x-b, y, a, b, c+y), (x, y-2*a-x, a+x, b, c),
            (x, y-c, a, b+x, c), (x, y-b, a, b, c+x),
        )
        for values in images:
            image = tuple(v % q for v in values)
            if image not in seen:
                xx, yy, aa, bb, cc = image
                assert (xx*yy + aa*aa + bb*cc) % q == 1
                seen.add(image)
                pending.append(image)
    assert len(seen) == q**4 + q*q
    nonzero_ternary = Counter((a*a + b*c) % q for a, b, c in
                              product(range(q), repeat=3) if a or b or c)
    assert min(nonzero_ternary.values()) == q * (q - 1) > (q*q + 1) // 2
    print(f"Even local type F_{q}: unipotent orbit {len(seen)}, "
          f"minimum nonzero-parameter orbit {min(nonzero_ternary.values())}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the exact checks are active.")
    for p in (3, 5, 7, 11, 13):
        squares = {t*t % p for t in range(1, p)}
        character = [0] + [1 if t in squares else -1 for t in range(1, p)]
        check_radical_phase_mean(p, character)
        unit_fibers = check_unit_fibers(p, character)
        matrices = list(product(range(p), repeat=4))
        if p <= 7:
            check_fourier_on_cone(p, matrices, character)
        result = check_radical_fibers(p, matrices, character)
        print(f"F_{p}: unit fibers {unit_fibers}, {len(matrices)} matrices, {result}")

    check_joint_radical_truncation()
    for q in (5, 13):
        check_even_permutation_orbit(q)


if __name__ == "__main__":
    main()
