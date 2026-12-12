"""Exact finite checks for the missing-prime lower sieve. Standard library only."""

from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, prod
from random import Random


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def product_prob(primes, omitted, v, cutoff):
    """Direct enumeration, with derivative of each probability polynomial."""
    cumulative = F()
    derivative = F()
    for pattern in product((0, 1), repeat=len(primes)):
        if prod(p for p, yes in zip(primes, pattern) if yes) >= cutoff:
            continue
        mass, slope = F(1), F()
        for p, yes in zip(primes, pattern):
            a, b = (v / p, F(1, p)) if p in omitted else (F(1, p), F())
            if not yes:
                a, b = 1 - a, -b
            mass, slope = mass * a, mass * b + slope * a
        cumulative += mass
        derivative += slope
    return cumulative, derivative


def derivative_check():
    primes = (2, 3, 5, 7, 11)
    cases = 0
    for omitted in subsets(primes):
        for v in (F(1, 2), F(2, 3), F(1)):
            for y in (2, 6, 11, 13, 35, 70):
                _, derivative = product_prob(primes, omitted, v, y)
                crossed = F()
                for q in omitted:
                    other = tuple(p for p in primes if p != q)
                    for yes in subsets(other):
                        if prod(yes) < y <= prod(yes) * q:
                            mass = F(1)
                            for p in other:
                                prob = v / p if p in omitted else F(1, p)
                                mass *= prob if p in yes else 1 - prob
                            crossed += mass / q
                assert crossed == -derivative >= 0
                cases += 1
    return cases


def quadratic_check():
    rng = Random(1200)
    cases = progressions = 0
    for primes in subsets((2, 3, 5, 7, 11, 13)):
        for y in (2, 4, 7, 11, 16, 27, 35, 105):
            support = {prod(s): s for s in subsets(primes) if prod(s) < y}
            phi = {m: prod(p - 1 for p in s) for m, s in support.items()}
            g = sum(F(1, f) for f in phi.values())
            v = prod(F(p - 1, p) for p in primes)
            # Compare with the actual fraction of good CRT residues.
            count = sum(prod(p - 1 for p in primes if p not in s)
                        for s in support.values())
            assert v * g == F(count, prod(primes))
            assert v * g == product_prob(primes, (), F(1), y)[0]
            weights = {
                d: (-1)**len(s) * d / g * sum(F(1, phi[m]) for m in support if m % d == 0)
                for d, s in support.items()
            }
            assert weights[1] == 1
            assert sum(a * b / lcm(d, e) for d, a in weights.items()
                       for e, b in weights.items()) == 1 / g
            norm = sum(map(abs, weights.values()))
            assert norm * g == sum(F(sum(d for d in support if m % d == 0), phi[m])
                                   for m in support)
            # Each possible pattern of hits gives the pointwise majorization.
            for hits in subsets(primes):
                value = sum(a for d, a in weights.items() if prod(hits) % d == 0)
                assert value**2 >= (not hits)
            cases += 1
            for p in (17, 29):
                # The class for p in an interval of p*y^2 plus a short remainder.
                size = p * y**2 + rng.randrange(p)
                residue = rng.randrange(p)
                forbidden = {q: rng.randrange(q) for q in primes}
                count = sum(all(n % q != a for q, a in forbidden.items())
                            for n in range(residue, size, p))
                assert count <= F(size, p) / g + norm**2
                progressions += 1
    return cases, progressions


def filling_check():
    primes = (2, 3, 5, 7)
    cases = 0
    for size in (1, 17, 71, 211):
        intervals = range(13, size + 13)
        for fixed in subsets(primes):
            extra = tuple(q for q in primes if q not in fixed)
            survivors = [n for n in intervals if all(n % q != q // 2 for q in fixed)]
            total = 0
            for residues in product(*(range(q) for q in extra)):
                total += sum(all(n % q != a for q, a in zip(extra, residues))
                             for n in survivors)
            assert total == len(survivors) * prod(q - 1 for q in extra)
            cases += 1
    return cases


if __name__ == "__main__":
    print("Averaged fillings:", filling_check())
    print("Product probability derivatives:", derivative_check())
    print("Selberg identities and progression bounds:", quadratic_check())
