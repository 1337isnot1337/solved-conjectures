"""Exact checks of the prime-time order index and finite residue-order bound."""

from fractions import Fraction
from itertools import accumulate, combinations
from math import gcd, prod

from verify_periodic_dissociated_powers import determinant
from verify_signed_support_patterns import power_vectors


def prime(n):
    return n >= 2 and all(n % a for a in range(2, int(n ** 0.5) + 1))


def orbit(value, p, modulus):
    result = {value}
    current = p * value % modulus
    while current != value:
        result.add(current)
        current = p * current % modulus
    return result


def prime_orders(vertices, modulus):
    return {q for x, y in combinations(vertices, 2)
            if prime(q := modulus // gcd(x - y, modulus))}


def remove_primary(vertices, modulus, q):
    while modulus % q == 0:
        modulus //= q
    return {v % modulus for v in vertices}, modulus


def check_frobenius_sets():
    counts = mixed = 0
    for modulus in range(2, 46):
        for p in (2, 3, 5, 7, 11):
            if modulus % p == 0:
                continue
            remaining = set(range(modulus))
            orbits = []
            while remaining:
                cycle = orbit(min(remaining), p, modulus)
                orbits.append(cycle)
                remaining -= cycle
            max_terms = len(orbits) if len(orbits) <= 7 else 2
            for k in range(1, max_terms + 1):
                for chosen in combinations(orbits, k):
                    vertices = set.union(*chosen)
                    orders = sorted(prime_orders(vertices, modulus))
                    mixed += len(orders) >= 2
                    weight = sum(len(orbit(1, p, q)) for q in orders)
                    assert weight <= 2 * (len(vertices) - 1)
                    for q in orders:
                        ratios = {(x - y) % modulus for x in vertices for y in vertices
                                  if modulus // gcd(x - y, modulus) == q}
                        units = orbit(1, p, q) | orbit(q - 1, p, q)
                        assert len(ratios) >= len(units)
                    for order in (orders, reversed(orders)):
                        current, m = vertices, modulus
                        for q in order:
                            assert q in prime_orders(current, m)
                            projected, m = remove_primary(current, m, q)
                            assert 2 * (len(current) - len(projected)) >= len(orbit(1, p, q))
                            current = projected
                    counts += 1
    assert len(orbit(1, 2, 3)) == 2 * (len({1, 2}) - 1)
    assert mixed > 0
    return counts, mixed


def index(poly, q):
    d = len(poly) - 1
    powers = power_vectors(q * (d - 1) + 1, poly)
    return abs(determinant([list(powers[j * q]) for j in range(d)]))


def valuation(num, p):
    assert num != 0
    v = 0
    while num % p == 0:
        v += 1
        num //= p
    return v


def reduce_poly(poly, p):
    poly = [v % p for v in poly]
    while poly and not poly[-1]:
        poly.pop()
    return poly


def gcd_poly(poly, other, p):
    a, b = reduce_poly(poly, p), reduce_poly(other, p)
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            start = len(a) - len(b)
            coeff = a[-1] * inv
            for j, v in enumerate(b):
                a[start + j] -= coeff * v
            a = reduce_poly(a, p)
        a, b = b, a
    return a


def check_time_prime():
    # Last polynomial is (X-1)^4 + 7X^2, Eisenstein at 7 after translation.
    polynomials = ([1, -3, 1], [1, -1, -1, -1, 1], [1, -4, 13, -4, 1])
    checked = 0
    for poly in polynomials:
        d = len(poly) - 1
        for q in (5, 7, 11, 13, 17, 19, 23, 29, 31):
            if q <= d + 1:
                continue
            current = reduce_poly(poly, q)
            pairs = 0
            while len(current) >= 2:
                derivative = [j * current[j] for j in range(1, len(current))]
                current = gcd_poly(current, derivative, q)
                pairs += len(current) - 1
            assert valuation(index(poly, q), q) == pairs
            checked += 1
    assert valuation(index(polynomials[-1], 7), 7) == 6
    # The quadratic has one split pair. Test actual order-index divisibility
    # against the quotient of the distinct roots whenever it splits modulo p.
    split_checks = 0
    for p in filter(prime, range(3, 260)):
        roots = [a for a in range(p) if (a * a - 3 * a + 1) % p == 0]
        if len(roots) != 2:
            continue
        quotient = roots[0] * pow(roots[1], -1, p) % p
        for q in (2, 3, 5, 7, 11, 13, 17, 19):
            if p != q:
                assert (index(polynomials[0], q) % p == 0) == (pow(quotient, q, p) == 1)
                split_checks += 1
    # Over F2 the two distinct roots of T²-3T+1 have order three.
    # Their eigenvalues merge at the third power: the centralizer grows
    # from 2² to 2⁴, attaining the depth-one lower bound q+1 exactly.
    vectors = power_vectors(5, polynomials[0])
    assert tuple(a % 2 for a in vectors[3]) == (1, 0)
    assert tuple(a % 2 for a in vectors[4]) == (0, 1)
    assert 2 ** (4 - 2) == 3 + 1
    return checked, split_checks


def check_angular_marks():
    denominators = (3, 5, 7, 11, 13, 17, 19)
    phases = list(accumulate((Fraction(1, q) for q in denominators), initial=Fraction(0)))
    marks = set()
    for x, y in combinations(phases, 2):
        diff = (y - x) % 1
        if diff.denominator in denominators:
            marks.add(diff.denominator)
    assert marks == set(denominators) and len(marks) == len(phases) - 1
    assert phases[-1].denominator == prod(denominators)
    return len(marks)


def check_quadratic_energy():
    # Exact Gram and successive-radius square decompositions on Gaussian
    # rationals, including unequal radii and a pair of equal radii.
    radii = tuple(map(Fraction, (1, 2, 2, 3, 6)))
    directions = ((Fraction(1), Fraction(0)), (Fraction(3, 5), Fraction(4, 5)),
                  (Fraction(-1), Fraction(0)), (Fraction(0), Fraction(1)),
                  (Fraction(-3, 5), Fraction(-4, 5)))
    angles = [(Fraction(1), Fraction(0))] * len(radii)
    for k in range(1, 18):
        angles = [(a * u - b * v, a * v + b * u)
                  for (a, b), (u, v) in zip(angles, directions)]
        gram = sum((min(x, y) / max(x, y)) ** k * (a * c + b * e)
                   for x, (a, b) in zip(radii, angles)
                   for y, (c, e) in zip(radii, angles))
        squares = 0
        for j, rad in enumerate(radii):
            coeff = 1 if j == 0 else 1 - (radii[j - 1] / rad) ** (2 * k)
            assert coeff >= 0
            for axis in (0, 1):
                term = sum((rad / radii[i]) ** k * angles[i][axis]
                           for i in range(j, len(radii)))
                squares += coeff * term ** 2
        assert gram == squares and 0 <= gram <= len(radii) ** 2
        squared_product = 1
        for i, j in combinations(range(len(radii)), 2):
            radius = (radii[i] / radii[j]) ** k
            cosine = sum(a * b for a, b in zip(angles[i], angles[j]))
            chord = 1 - 2 * radius * cosine + radius ** 2
            squared_product *= chord
            damping = Fraction(99, 100)
            smoothed = 1 - 2 * damping * radius * cosine + (damping * radius) ** 2
            assert smoothed >= damping * chord
        assert squared_product <= len(radii) ** len(radii)
    return k


if __name__ == "__main__":
    print("Frobenius-stable sets and sets witnessing multiple prime orders:", *check_frobenius_sets())
    print("Time-prime and split-prime power-index checks:", *check_time_prime())
    print("Distinct exact prime marks on one path:", check_angular_marks())
    print("Exact quadratic energy, smoothing and Remak bounds:", check_quadratic_energy())
