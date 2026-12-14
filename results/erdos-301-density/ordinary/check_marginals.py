#!/usr/bin/env python3
"""Finite arithmetic checks for the marginal and intersection arguments."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod


def interval_check():
    endpoints = (6, 10, 15)
    assert F(1, 6) == F(1, 10) + F(1, 15)
    blocks = [(F(j, 18), F(j, 15)) for j in endpoints]
    assert blocks[0][0] == F(1, 3) and blocks[-1][1] == 1
    assert all(b < c for (_, b), (c, _) in zip(blocks, blocks[1:]))
    width = F(1, 15) - F(1, 18)
    loss = sum((b - a) / j for (a, b), j in zip(blocks, endpoints))
    loss -= 2 * (width + width / 3)
    assert loss == F(1, 270)
    assert (F(2, 3) - loss) / (1 - F(1, 9)) == F(179, 240)
    # First two terms in 2 atanh(1/2) are a lower bound for log 3.
    assert F(19, 10) * 2 * (F(1, 2) + F(1, 24)) > 2


def sample():
    # Six pair labels and a three-variable congruence. Try units in the
    # specified windows, solving the two successive linear congruences.
    labels = dict(zip(combinations(range(4), 2), (37, 41, 43, 47, 53, 59)))
    u = [prod(p for pair, p in labels.items() if i in pair) for i in range(4)]
    q = 2**45
    modulus = prod(range(2, 257))

    def units(j, r=0, step=1):
        lo = (q * (400 + 2 * (j - 1)) + 400 * u[j] - 1) // (400 * u[j])
        hi = q * (401 + 2 * (j - 1)) // (400 * u[j])
        for x in range(lo + (r - lo) % step, hi + 1, step):
            if gcd(x, modulus) == 1:
                yield x

    m1 = next(units(1))
    d = gcd(u[3], u[0])
    m2 = next(units(2, -u[1] * m1 * pow(u[2], -1, d), d))
    s = u[1] * m1 + u[2] * m2
    step = u[0] // d
    assert s % d == 0
    r3 = -(s // d) * pow(u[3] // d, -1, step)
    for m3 in units(3, r3, step):
        m0, rem = divmod(s + u[3] * m3, u[0])
        assert not rem
        if gcd(m0, modulus) == 1:
            break
    else:
        raise AssertionError("no rough solution found")
    m = (m0, m1, m2, m3)
    w = prod(labels.values())
    n = [w // u[i] * (prod(m) // m[i]) for i in range(4)]
    assert len(set(n)) == 4 and F(1, n[0]) == sum(F(1, b) for b in n[1:])
    for pair, p in labels.items():
        assert {i for i, x in enumerate(n) if x % p} == set(pair)
    for i in range(4):
        others = [j for j in range(4) if j != i]
        e = {j: labels[tuple(sorted((i, j)))] for j in others}
        d = {j: labels[tuple(k for k in others if k != j)] for j in others}
        assert prod(e.values()) == u[i]
        assert prod(d.values()) * prod(m[j] for j in others) == n[i]
        for j in others:
            assert prod(d.values()) * e[j] // d[j] == u[j]
    print("Four roots and six pair marks checked on", n)


def local_counts():
    for p in (2, 3, 5, 7, 11):
        units = range(1, p)
        # Count units of the lifted quotient at a prime of E with binomial
        # m_2 + m_3 = 0 mod p and first coefficient p. Only m_2 need lift.
        lifts = 0
        for m1, m2, m3 in product(units, repeat=3):
            if (m2 + m3) % p == 0:
                lifts += sum((m1 + (m2 + m3) // p + a) % p != 0 for a in range(p))
        assert lifts == (p - 1) ** 3
        # Two binomials with different missing variables have rank two.
        # At a common label only one ratio allows three units.
        for u in units:
            pairs = [(a, b, c) for a, b, c in product(units, repeat=3)
                     if (b + u * c) % p == 0]
            for v in units:
                assert sum((a + v * c) % p == 0 for a, _, c in pairs) == p - 1
                assert sum((b + v * c) % p == 0 for _, b, c in pairs) == (
                    (p - 1) ** 2 if u == v else 0)
    # Three independent unit-ratio tests at coprime moduli.
    moduli = (2, 3, 5)
    residues = [a for a in range(prod(moduli)) if gcd(a, prod(moduli)) == 1]
    hits = sum(all((v[(j + 1) % 3] + v[(j + 2) % 3]) % p == 0
                   for j, p in enumerate(moduli))
               for v in product(residues, repeat=3))
    assert hits == len(residues) ** 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    interval_check()
    sample()
    local_counts()
    print("Interval, diagonal, binomial, lift and CRT checks passed")
