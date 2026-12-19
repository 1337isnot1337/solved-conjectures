#!/usr/bin/env python3
"""Exact toy distributions for the second moment in divisor-obstruction.md."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod


def omega(x):
    p = 2
    s = 0
    while p * p <= x:
        while x % p == 0:
            s += 1
            x //= p
        p += 1
    return s + (x > 1)


def models(bands):
    ws = [sum(F(1, p) for p in ps) for ps in bands]
    return [(prod(chosen), 1 / (prod(chosen) * prod(ws)))
            for chosen in product(*bands)]


def check(members, bands, cap):
    # Toy sizes, so U need not be large. All inequalities preceding the
    # asymptotic estimate of the sum over u are valid also for U < 1.
    weights = models(bands)
    assert sum(prob for r, prob in weights) == 1
    avg = F(1, len(members))
    atoms = defaultdict(F)
    for m in members:
        for r, pr in weights:
            for x in range(2**(m-1) + 1, 2**m + 1):
                if omega(x) <= cap:
                    atoms[x*r] += avg * pr / (2**m)
    direct = sum(v * p**2 for v, p in atoms.items())
    grouped = F()
    tilted = F()
    k = len(bands)
    pairs = 0
    for (r, pr), (s, ps) in product(weights, repeat=2):
        g = gcd(r, s)
        a, b = r // g, s // g
        matches = omega(g)
        assert omega(a) == omega(b) == k - matches
        for m, n in product(members, repeat=2):
            pairs += 1
            u_limit = min(F(2**m, b), F(2**n, a))
            t = F(2**m*r, 2**n*s)
            assert a*b*u_limit**2 / 2**(m+n) == min(t, 1/t)
            factor = avg**2 * pr * ps * g * a * b / 2**(m+n)
            for u in range(1, int(u_limit) + 1):
                keep = (b*u > 2**(m-1) and a*u > 2**(n-1)
                        and omega(b*u) <= cap and omega(a*u) <= cap)
                tilt = F(3, 2)**(cap-k+matches-omega(u))
                assert int(keep) <= tilt
                grouped += factor*u*int(keep)
                tilted += factor*u*tilt
    assert 0 < direct == grouped <= tilted
    return pairs, len(atoms)


def check_nested():
    # If a product x*r has r supported above the earlier cutoff, then
    # its component at the earlier cutoff divides x. Test all tiny examples.
    cases = 0
    for a, x in combinations(range(2, 36), 2):
        if max(prime_factors(a)) > 7 or x % a == 0:
            continue
        for r in (11, 13, 11*17, 13*19):
            v = x*r
            small = prod(p for p in prime_factors(v) if p <= 7)
            assert x % small == 0 and small % a != 0
            cases += 1
    return cases


def prime_factors(x):
    d = 2
    while d * d <= x:
        while x % d == 0:
            yield d
            x //= d
        d += 1
    if x > 1:
        yield x


if __name__ == "__main__":
    total = 0
    for members in ((3, 5, 7), (4, 5, 6), (6, 8)):
        for bands in (((2, 3),), ((2, 3), (5, 7)), ((2, 3), (5,), (11, 13))):
            for cap in (1, 2, 4):
                total += check(members, bands, cap)[0]
    print("Paired scale and multiplier choices", total)
    print("Nested cutoff checks", check_nested())
