"""Exact cross-checks for the constant-loss proof. Run with python3 checks.py."""

from fractions import Fraction as Q
from itertools import product
from math import gcd


def check_constants():
    # pi < 22/7. Square the positive quantities to remove sqrt(3).
    assert 4 * Q(22, 7) ** 2 < 27 * Q(121, 100) ** 2
    r = Q(794, 1000)
    assert r**3 > Q(1, 2)
    t = Q(59, 1600)
    odd_sum = sum(Q(sum(gcd(n, m) == 1 for n in range(1, m)), m**3)
                  for m in range(3, 20, 2))
    assert odd_sum < Q(31, 200)
    assert odd_sum + Q(1, 40) < Q(9, 50)
    assert Q(333, 1000) ** 3 > t
    assert 1 - 1 / (2 * (1 + t)) < Q(13, 25)
    assert 20 * 60**2 * Q(1, 2**30) < Q(1, 1000)
    assert Q(61, 60) ** 4 < 2
    bound = (Q(1, 1000) + Q(26, 25) * t
             + Q(121, 100) * Q(333, 1000) / (1 - r))
    assert bound < 2
    print("Rational upper bound for total cost including omissions", bound)


def check_intervals():
    count = 0
    for m in range(2, 22):
        for n in range(1, m):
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
                lengths = {h: [Q(0)] * h for h in (1, 2, 3, 4, 8, 16)}
                for lo, hi in zip(ends, ends[1:]):
                    t = (lo + hi) / 2
                    u, v = round(m * t), round(n * t)
                    if max(abs(m * t - u), abs(n * t - v)) * 2 < x:
                        w = m * v - n * u
                        for h in lengths:
                            lengths[h][w % h] += hi - lo
                for h, row in lengths.items():
                    assert max(row) <= x * x / h + x / m
                    count += h
    print("Exact interval bounds checked", count)


def check_congruences():
    count = 0
    for modulus in (2, 4, 8):
        target = modulus // 2
        residues = range(modulus)
        for g in (1, 2, 3, 4, 6, 8):
            values = [(g*u + k) % modulus
                      for u in residues for k in range(g)]
            assert all(values.count(r) == g for r in residues)
        # The two reduced hits with an odd first coefficient. Here the
        # first rounding vector is zero and the second is (w,y,z).
        for w, y, z in product(residues, repeat=3):
            for m, n in ((3, 1), (5, 2), (1, 6)):
                hits = sum((n*u + w + b*y + c*z) % modulus == target
                           for u, b, c in product(residues, repeat=3)
                           if m*u % modulus == target)
                h = gcd(m*y, m*z, modulus)
                allowed = (m*w - (m-n)*target) % h == 0
                assert hits == (modulus * h if allowed else 0)
                count += 1
    print("Modular pair counts checked", count)


if __name__ == "__main__":
    check_constants()
    check_intervals()
    check_congruences()
