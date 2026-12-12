"""Exact checks for the simultaneous sparse prime-power bound."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd


def sumsets(support, maximum):
    levels = [{0}]
    for _ in range(maximum):
        levels.append({a + b for a in levels[-1] for b in support})
    return levels


def check_shadows():
    count = 0
    for size in range(2, 6):
        for tail in combinations(range(1, 11), size - 1):
            levels = sumsets((0, *tail), 10)
            for k in range(1, len(levels)):
                for m in range(k + 1):
                    lower = Fraction(comb(k - m + size - 1, size - 1),
                                     comb(k + size - 1, size - 1))
                    assert Fraction(len(levels[k - m]), len(levels[k])) >= lower
                    assert lower >= 1 - Fraction(m * (size - 1), k + 1)
                    count += 1
    return count


def check_local_translates(p, depth, m):
    # The two extreme coefficients vanish mod p; only the interior one is a unit.
    support = (0, 1, 3)
    modulus = p ** (depth * m)
    coeffs = {0: 1}
    for _ in range(m):
        power = {}
        for i, c in coeffs.items():
            for j, f in zip(support, (p, 1, p)):
                power[i + j] = (power.get(i + j, 0) + c * f) % modulus
        coeffs = power
    k = m + 1
    sites = sorted(sumsets(support, k)[k])
    vectors = []
    for shift in support:
        vectors.append(tuple(coeffs.get(i - shift, 0) for i in sites))
    images = set()
    for scalars in product(range(modulus), repeat=len(vectors)):
        images.add(tuple(sum(a * b for a, b in zip(scalars, col)) % modulus
                         for col in zip(*vectors)))
    assert len(images) == modulus ** len(vectors)
    return len(images)


def sqrt_two_unit_norm(value):
    # Norm of value - alpha, alpha = 1 + sqrt(2).
    return value * value - 2 * value - 1


def ideal_norm(modulus, center):
    # (modulus, alpha-center). Substituting alpha=center presents this quotient
    # as the cyclic group of order gcd(modulus, minpoly(center)).
    return gcd(modulus, sqrt_two_unit_norm(center))


def check_prime_powers():
    residues = {}
    for p, depth in ((7, 2), (17, 3)):
        roots = [0]
        for a in range(1, depth + 1):
            modulus = p ** a
            roots = [r + digit * (modulus // p) for r in roots for digit in range(p)
                     if sqrt_two_unit_norm(r + digit * (modulus // p)) % modulus == 0]
            assert len(roots) == 2 and (roots[1] - roots[0]) % p
            assert all(ideal_norm(modulus, r) == modulus for r in roots)
            # At least one coefficient of c0+c1*X is a unit. It cannot vanish
            # at both reduced roots, so exactly half the mass is the maximum.
            for c0, c1 in product(range(p), repeat=2):
                if (c0, c1) != (0, 0):
                    assert sum((c0 + c1 * r) % p == 0 for r in roots) <= 1
        residues[p ** depth] = roots[0]
    (u, ru), (v, rv) = residues.items()
    center = ru + u * ((rv - ru) * pow(u, -1, v) % v)
    assert ideal_norm(u * v, center) == u * v
    assert sqrt_two_unit_norm(center) != 0
    for p in (3, 5, 11, 13):
        # A Frobenius two-cycle cannot be taken by a nonzero linear test.
        assert all(sqrt_two_unit_norm(r) % p for r in range(p))
        for c0, c1 in product(range(p), repeat=2):
            if (c0, c1) != (0, 0):
                # Norm(c0+c1*alpha) from alpha+alpha'=2, alpha*alpha'=-1.
                assert (c0 * c0 + 2 * c0 * c1 - c1 * c1) % p
    for a in range(1, 12):
        assert ideal_norm(2 ** a, 1) == 2
    return u * v


def check_integer_optimization():
    count = 0
    for k in range(1, 11):
        for den in range(1, 19):
            for num in range(1, den + 1):
                b = Fraction(num, den)
                if b < Fraction(1, k + 1):
                    continue
                for i in range(1, 32):
                    t = Fraction(i, 31)
                    if t <= b:
                        continue
                    m = max(range(1, k + 1), key=lambda j: j * t - b * j * j)
                    assert 4 * b * (m * t - b * m * m) >= t * t - b * b
                    count += 1
    return count


if __name__ == "__main__":
    print("Sumset shadow comparisons:", check_shadows())
    for prime, depth, power in ((2, 2, 1), (3, 2, 1), (2, 2, 2), (3, 1, 2)):
        print("Independent translate images:", prime, depth, power,
              check_local_translates(prime, depth, power))
    print("Joint split-prime quotient order:", check_prime_powers())
    print("Prime-energy integer optimization checks:", check_integer_optimization())
