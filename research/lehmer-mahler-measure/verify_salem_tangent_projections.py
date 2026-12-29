#!/usr/bin/env python3
"""Finite checks for the Salem tangent projections and their odd ramified ranks."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt


def legendre(value, prime):
    residue = pow(value % prime, (prime - 1) // 2, prime)
    return -1 if residue == prime - 1 else residue


def check_odd_prime(prime):
    points = list(product(range(prime), repeat=5))

    def norm(point):
        a, x, y, u, v = point
        return (a * a + x * y + u * v) % prime

    sphere = [point for point in points if norm(point) == 1]
    assert len(sphere) == prime**4 + prime**2
    origin = (1, 0, 0, 0, 0)
    antipode = (prime - 1, 0, 0, 0, 0)
    counts = Counter(point[0] for point in sphere if point not in (origin, antipode))
    for value in range(prime):
        assert counts[value] == (prime + int(value in (1, prime - 1))) * (prime**2 - 1)
    if prime == 5:
        check_merged_block(prime, sphere, counts, origin)
    # The unit vectors a and a+e are independent when e is isotropic and orthogonal to a.
    inv_two = pow(2, -1, prime)
    gram = sum(legendre(a, prime) * legendre(a + inv_two * y, prime)
               for a, _, y, _, _ in points)
    assert gram == 0
    # Value at the original unit under the uniform full-sphere average.
    numerator = sum(legendre(point[0], prime) for point in sphere)
    if prime % 4 == 3:
        assert numerator == 0

    ternary = Counter((x * y + z * z) % prime
                      for x, y, z in product(range(prime), repeat=3))
    ternary[0] -= 1
    assert ternary[0] == prime**2 - 1
    assert min(ternary.values()) >= prime * (prime - 1)
    print(f"F_{prime}: {len(sphere) // 2} unit lines, ternary orbit sizes {sorted(set(ternary.values()))}")


def check_merged_block(prime, sphere, counts, origin):
    """Check idempotence and rank of the predicted even-parity block on actual lines."""
    lines = [point for point in sphere if point < tuple(-v % prime for v in point)]
    rank = (prime**2 + 1) * (prime + 2) // 2
    diagonal = Fraction(rank, len(lines))
    # The common block projector is b P_const minus 2(b-1) Z / q.
    off_diagonal = {r: diagonal - Fraction(2 * (rank - 1), prime * count)
                    for r, count in counts.items()}
    half = pow(2, -1, prime)

    def entry(left, right):
        if left == right:
            return diagonal
        a, x, y, u, v = left
        b, h, j, k, w = right
        r = (a * b + half * (x * j + h * y + u * w + k * v)) % prime
        return off_diagonal[r]

    row = [entry(origin, point) for point in lines]
    assert sum(row) == 1 and len(lines) * diagonal == rank
    # Transitivity reduces the exact matrix-square check to one row.
    for target, expected in zip(lines, row):
        actual = sum(value * entry(point, target) for point, value in zip(lines, row))
        assert actual == expected
    print(f"F_{prime}: rank-{rank} projector on {len(lines)} unit lines squares to itself")


def check_dyadic_planes(split):
    def norm(point):
        a, b, x, y, u, v = ((point >> bit) & 1 for bit in range(6))
        return (a * b + x * y + u * v + (0 if split else a + b)) % 2

    planes = set()
    for left, right in combinations(range(1, 64), 2):
        plane = tuple(sorted((left, right, left ^ right)))
        values = sum(map(norm, plane))
        if values == (1 if split else 3):
            planes.add(plane)
    assert len(planes) == (280 if split else 120)
    for unit in range(1, 64):
        if norm(unit):
            assert sum(unit in plane for plane in planes) == 10
    if not split:
        assert sum(1 in plane and 2 in plane for plane in planes) == 1
    kind = "split" if split else "nonsplit"
    print(f"F_2: {len(planes)} {kind} planes, 10 incident to every unit vector")


def polynomial_product_mod_two(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return result


def derivative_mod_two(poly):
    return sum(((poly >> degree) & 1) << (degree - 1)
               for degree in range(1, poly.bit_length(), 2))


def check_plastic_progression():
    # Bit i is the coefficient of X^i over F_2.
    f, reciprocal = 0b1011, 0b1101
    derivative_term = (polynomial_product_mod_two(derivative_mod_two(f), reciprocal)
                       ^ polynomial_product_mod_two(f, derivative_mod_two(reciprocal)))
    w = polynomial_product_mod_two(f, reciprocal) ^ (derivative_term << 1)
    assert w == 0b1010101  # (X+1)^6.
    prime = 4019
    assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
    assert prime % 120 == 59 and prime % 49 == 1
    assert (3 * prime + 4) % 49 == 7 and prime % 4 == 3
    print(f"p={prime}: trace degree {3 * (prime + 1)}, ramified signs at p and 7 checked")


def check_balanced_progression():
    # After deleting the three torsion roots, reciprocal-pair Frobenius orbits
    # of the N-th roots of unity give precisely the dyadic trace-field primes.
    prime = 311
    order = prime + 4
    remaining = set(range(order)) - {0, order // 3, 2 * order // 3}
    counts = Counter()
    while remaining:
        start = min(remaining)
        negative = -start % order
        orbit = {start, negative}
        current = 2 * start % order
        while current not in (start, negative):
            orbit.update((current, -current % order))
            current = 2 * current % order
        residue_degree = len(orbit) // 2
        counts[residue_degree, 1 if current == start else -1] += 1
        remaining.difference_update(orbit)
    assert counts == {(2, -1): 1, (3, 1): 1, (3, -1): 1, (4, 1): 1,
                      (6, 1): 4, (12, 1): 10}
    assert sum(f * n for (f, _), n in counts.items()) == (prime + 1) // 2
    for f, _ in counts:
        oriented = 2 * f * (counts[f, 1] + counts[f, -1])
        assert oriented <= gcd(order, 2**f - 1) + gcd(order, 2**f + 1)
    print(f"p={prime}: reciprocal-pair orbits give {sum(counts.values())} dyadic primes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    for q in (3, 5, 7, 11):
        check_odd_prime(q)
    for split_type in (False, True):
        check_dyadic_planes(split_type)
    check_plastic_progression()
    check_balanced_progression()
