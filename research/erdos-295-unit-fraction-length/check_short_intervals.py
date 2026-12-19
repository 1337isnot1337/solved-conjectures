"""Exact small checks for the sieve and the signed differences of edited cores."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod


def prime_factors(n):
    factors = set()
    for prime in range(2, isqrt(n) + 1):
        while n % prime == 0:
            factors.add(prime)
            n //= prime
    if n > 1:
        factors.add(n)
    return factors


def sieve(z):
    factors = {d: prime_factors(d) for d in range(1, z + 1)}
    phi = {d: prod(p - 1 for p in ps) for d, ps in factors.items()
           if prod(ps) == d}
    normalizer = sum(Fraction(1, f) for f in phi.values())
    weights = {}
    for d in phi:
        scale = Fraction((-1) ** len(factors[d]) * d, phi[d]) / normalizer
        weights[d] = scale * sum(Fraction(1, phi[u]) for u in phi
                                 if u * d <= z and gcd(u, d) == 1)
    assert weights[1] == 1 and max(map(abs, weights.values())) == 1
    assert sum(a * b / lcm(d, f) for d, a in weights.items()
               for f, b in weights.items()) == 1 / normalizer
    return weights


def check_sieves():
    for z in range(2, 33):
        weights = sieve(z)
        for x, length in [(137, 19), (960, 41), (19997, 103)]:
            candidates = range(max(length, z) + 1, 3 * length + 1)
            counts = {m: (x + length) // m - x // m for m in candidates}
            exact = sum(c for m, c in counts.items() if prime_factors(m) == {m})
            weighted = sum(c * sum(a for d, a in weights.items() if m % d == 0) ** 2
                           for m, c in counts.items())
            by_lcm = {}
            for d, a in weights.items():
                for f, b in weights.items():
                    r = lcm(d, f)
                    by_lcm[r] = by_lcm.get(r, 0) + a * b
            expanded = sum(w * sum(c for m, c in counts.items() if m % r == 0)
                           for r, w in by_lcm.items())
            assert exact <= weighted == expanded
    print("Sieve cutoffs checked: 2 through 32, three intervals each")


def check_edits():
    cases = 0
    signs = {-1: 0, 0: 0, 1: 0}
    # Independent presence in either core permits all three signs in the band.
    for n in range(13, 86):
        for distance in (1, 2, 3):
            lower = range(n, n + distance)
            start = (2718 * n) // 1000 - 1
            band = range(start, start + 2 * distance + 1)
            witnesses = {}
            for x in lower:
                for p in prime_factors(x):
                    if p <= len(band) or p * p <= x + band[-1]:
                        continue
                    witnesses[p] = next((i for i, y in enumerate(band)
                                         if y % p == 0), None)
            if not witnesses:
                continue
            common = lcm(*lower, *band)
            bottom = sum(common // x for x in lower)
            top = [common // y for y in band]
            for coeffs in product((-1, 0, 1), repeat=len(band)):
                numerator = bottom + sum(c * u for c, u in zip(coeffs, top))
                assert (common // gcd(numerator, common)) % prod(witnesses) == 0
                cases += 1
                for index in witnesses.values():
                    signs[0 if index is None else coeffs[index]] += 1
    assert all(signs.values())
    print("Signed core differences:", cases, "upper signs:", signs)


if __name__ == "__main__":
    check_sieves()
    check_edits()
