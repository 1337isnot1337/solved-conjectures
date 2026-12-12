#!/usr/bin/env python3
"""Finite checks for the sampling argument in Erdős 854. No analytic claims."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def require(test, tag):
    if not test:
        raise AssertionError(tag)


def shifts():
    # Samples of length four. The threshold is 2/3. Keep the exact binomial
    # bound (1/3)^4 for a sample missing every witness.
    X, m, radius = 12, 4, 2
    M = 8 * X
    cases = samples = multiple = 0
    for B in combinations(range(7), 4):
        for C in ((1, 5, 8), (2, 4, 7, 12), (6, 7, 8)):
            forbidden = {c - b for c in C for b in B}
            A = set(range(-X, X + 1)) - forbidden
            hits = Counter(a + b for a in A for b in B)
            high = [y for y, count in hits.items() if 3 * count > 2 * len(B)]
            buckets = defaultdict(list)
            good_count = 0
            for row in product(B, repeat=m):
                samples += 1
                uncovered = sum(all(y - b not in A for b in row) for y in high)
                if uncovered * 3**m > 2 * M:
                    continue
                good_count += 1
                for shift in range(radius + 1):
                    buckets[tuple(b + shift for b in row)].append(shift)
            require(2 * good_count >= len(B)**m, "sampling")
            choices = max(buckets.values(), key=len)
            P = [choices[0] - shift for shift in choices]
            require(len(set(P)) == len(P) and 0 in P, "diagonal shifts")
            require(2 * len(P) * M**m >= (radius + 1) * len(B)**m, "shift count")
            multiple += len(P) > 1
            for v in P:
                # Sum F(x+v) over C. Use integers throughout.
                require(3**m * sum(hits[x + v] for x in C)
                        <= len(B) * (2 * 3**(m-1) * len(C) + 2 * M),
                        "translated zeros")
            counts = Counter(b - p for b in B for p in P)
            require(sum(z*z for z in counts.values()) <= len(P)**2 * len(B),
                    "convolution contraction")
            cases += 1
    require(multiple > 0, "nontrivial shifts")
    print(f"{cases} endpoint fixtures, {samples} samples, {multiple} multishift fixtures")


def upper_sieve():
    # A signed sum of four roots of unity is a Gaussian integer. Python's
    # real and imaginary parts below are integers of magnitude under 2**40.
    M = 512
    primes = (3, 5, 7, 11)
    phases = (1, 1j, -1, -1j)
    count = 0
    for classes in product(range(3), repeat=len(primes)):
        hits = [sum(x % p == a for p, a in zip(primes, classes, strict=True))
                for x in range(M)]
        nu = [1 - k + comb(k, 2) for k in hits]
        B = [x for x in range(M // 8 + 1) if not hits[x]]
        require(B and all(t >= int(not k) for t, k in zip(nu, hits, strict=True)),
                "even truncation")
        for xi in ((0, 1), (1, 2, 3), (0, 1, 2, 3)):
            coeff = {h: sum(phases[-(x*h) % 4] for x in B) for h in xi}
            poly = [sum(a * phases[x*h % 4] for h, a in coeff.items())
                    for x in range(M)]
            lhs = sum(t * (v * v.conjugate()).real
                      for t, v in zip(nu, poly, strict=True))
            mass = sum((a*a.conjugate()).real for a in coeff.values())
            require(sum(poly[x] for x in B) == mass, "duality")
            require(mass**2 <= lhs * len(B), "Cauchy bound")
            transforms = [sum(t * phases[x*h % 4] for x, t in enumerate(nu))
                          for h in range(4)]
            rhs = sum(ah * ak.conjugate() * transforms[(h - k) % 4]
                      for h, ah in coeff.items() for k, ak in coeff.items())
            require(lhs == rhs, "Gram matrix")
            bound = max(abs(z.real) + abs(z.imag) for z in transforms[1:])
            require(lhs <= (sum(nu) + bound * len(xi)) * mass, "row sum")
            count += 1
    print(f"{count} upper sieve and Fourier matrix checks")


if __name__ == "__main__":
    shifts()
    upper_sieve()
