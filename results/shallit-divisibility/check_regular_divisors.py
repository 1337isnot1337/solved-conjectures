"""Exact finite checks for the two proofs on regular divisor languages."""

from fractions import Fraction
from itertools import product
from math import gcd
from random import Random


def factors(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def strip(n, k):
    while (d := gcd(n, k)) > 1:
        n //= d
    return n


def loop_tests():
    # Compare the bounded list (4) with independent prime-exponent vectors.
    total = dependent = 0
    for k, h, e in [(2, 2, 1), (4, 2, 2), (6, 6, 1), (8, 2, 3), (9, 3, 2), (36, 6, 2)]:
        for l, d, w in [(0, 1, 1), (1, 1, 1), (0, 2, 1), (0, 1, 2)]:
            for u, v, last in product(range(k**l), range(k**d), range(k**w)):
                if (not l and v < k**(d-1)) or (l and u == 0) or last % k == 0:
                    continue
                p = (k**d - 1) * u + v
                c = (k**d - 1) * last - v * k**w
                a, f = p, 0
                while a % h == 0:
                    a //= h
                    f += 1
                cover = {a * h**j: j for j in range(e)}
                s = factors(k)
                numerator, denominator = factors(abs(c)), factors(p)
                ratios = [Fraction(numerator.get(i, 0) - denominator.get(i, 0), s[i]) for i in s]
                test = len(set(ratios)) == 1 and strip(abs(c), k) == strip(p, k)
                assert test == (abs(c) in cover)
                value = u
                for t in (1, 2, 3):
                    value = value * k**d + v
                    b = value * k**w + last
                    assert (k**d - 1) * b == p * k**(d*t + w) + c
                    if test:
                        m = e * (d*t + w) + f - cover[abs(c)]
                        coprime = strip(abs(c), k)
                        phi = coprime
                        for prime in factors(coprime):
                            phi = phi // prime * (prime - 1)
                        mod = strip(b, k)
                        assert (pow(k, 2*m*phi*coprime, mod) - 1) % mod == 0
                total += 1
                dependent += test
    assert 0 < dependent < total
    return total, dependent


def row_tests():
    # Exercise both conditions of (5), including nonmonic linear factors.
    rng = Random(14)
    total = failures_at_second_test = 0
    for k, l in [(2, 4), (3, 3), (4, 2), (6, 2), (8, 2)]:
        y = k**l
        for p, b, d in product(range(1, 7), range(y // k, y), range(1, 9)):
            c = d*b - p*y
            if c == 0:
                continue
            for s in (1, 2, 4):
                high = y**(s + 1)
                for n in (0, high-1, b * rng.randrange(high // b), rng.randrange(high)):
                    rows = [(n // y**i) % y for i in range(s + 1)]
                    v = d * sum(x * p**(s-i) * (-c)**i for i, x in enumerate(rows))
                    u = d * sum(x * p**(s-i) * sum(
                        (p*y)**(i-1-j) * (-c)**j for j in range(i)
                    ) for i, x in enumerate(rows))
                    t, rem = divmod(v, p*y + c)
                    assert p**s * d*n == (p*y + c)*u + v
                    assert (rem == 0 and (u+t) % p**s == 0) == (n % b == 0)
                    failures_at_second_test += rem == 0 and n % b != 0
                    total += 1
    assert failures_at_second_test
    return total, failures_at_second_test


def suffix_tests():
    # Enumerate all powers after the length cutoff by a finite modular orbit.
    families = [(2, 3, 0), (2, -3, 1), (6, 2, 0), (6, 5, 1), (10, -6, 0)]
    total = endings = 0
    for k, c, q in families:
        for j in range(2, 8):
            b = (k**j + c) * k**q
            if b > 1300:
                break
            mod = strip(b, k)
            if mod == 1:
                continue
            factor = b // mod
            scale, len_base = k, 1
            while scale <= b:
                scale *= k
                len_base += 1
            powers = set()
            v = 1
            while v not in powers:
                powers.add(v)
                v = k*k*v % mod
            expected = {scale - factor*r for r in powers}
            actual = set()
            power = scale
            if len_base % 2:
                power *= k
            seen = set()
            while power % mod not in seen:
                seen.add(power % mod)
                for r in range(1, mod):
                    n = factor * (power - r)
                    if n % b == 0:
                        actual.add(n % scale)
                power *= k*k
            assert actual == expected and len(actual) == len(powers)
            total += 1
            endings += len(actual)
    return total, endings


if __name__ == "__main__":
    print("divisor splits and dependent splits", loop_tests())
    print("row tests and false positives removed by the final congruence", row_tests())
    print("modular orbits and exact suffixes", suffix_tests())
