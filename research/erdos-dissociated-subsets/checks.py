"""Exact cross-checks for the constant-loss proof. Run with python3 checks.py."""

from fractions import Fraction as Q
from itertools import product
from math import gcd


def check_constants():
    # pi < 22/7. Square the positive quantities to remove sqrt(3).
    assert 4 * Q(22, 7) ** 2 < 27 * Q(121, 100) ** 2
    r = Q(794, 1000)
    assert r**3 > Q(1, 2)
    assert Q(34, 100) ** 3 > Q(5, 128)
    assert 20 * 64**2 * Q(1, 2**32) < Q(1, 1000)
    assert Q(65, 64) ** 4 < 2
    bound = (Q(1, 1000) + Q(15, 256)
             + Q(121, 100) * Q(34, 100) * (1 / (1 - r) - 1 + r))
    assert bound < 2
    print("Rational upper bound for total cost including omissions", bound)


def check_intervals():
    count = 0
    for m in range(3, 24, 2):
        for n in range(1, m, 2):
            if gcd(m, n) > 1:
                continue
            for x in (Q(1, 12), Q(2, 7), Q(3, 5), Q(1)):
                # Partition the real circle at all error-window endpoints.
                cuts = {Q(0), Q(1)}
                for a in (m, n):
                    for j in range(a):
                        for sign in (-1, 1):
                            cuts.add(((j + sign * x / 2) / a) % 1)
                ends = sorted(cuts)
                lengths = {h: Q(0) for h in (1, 2, 3, 4, 8, 16)}
                for lo, hi in zip(ends, ends[1:]):
                    t = (lo + hi) / 2
                    u, v = round(m * t), round(n * t)
                    if max(abs(m * t - u), abs(n * t - v)) * 2 < x:
                        w = m * v - n * u
                        for h in lengths:
                            if w % h == 0:
                                lengths[h] += hi - lo
                for h, length in lengths.items():
                    assert length <= x * x + h * x / m
                    count += 1
    print("Exact interval bounds checked", count)


def check_congruences():
    count = 0
    for modulus in (2, 4, 8):
        residues = range(modulus)
        # After replacing U by the first label, the eliminated equation
        # ranges over all triples W. Check both targets by direct enumeration.
        for w, y, z in product(residues, repeat=3):
            h = gcd(y, z, modulus)
            for target in (0, modulus // 2):
                hits = sum((3*u + w + b*y + c*z) % modulus == target
                           for u, b, c in product(residues, repeat=3)
                           if u == target)
                assert hits == (modulus * h if w % h == 0 else 0)
                count += 1
    print("Modular pair counts checked", count)


if __name__ == "__main__":
    check_constants()
    check_intervals()
    check_congruences()
