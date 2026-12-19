"""Evaluate a rational linear form in the unconditional first and second moments."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, lcm, prod


@cache
def ways(j):
    return factorial(3*j) // (6**j * factorial(j))


def contributions(forms, n):
    k0 = n//2
    constant = F(0)
    raw = {}
    for key, weight in forms.items():
        if key == ("one",):
            constant += weight
        elif key[0] == "mean":
            _, h, a, j = key
            t = (n-h)//3
            for b in range(t+1) if j == -1 else (j,):
                u = a+3*b
                constant += weight * F(n*comb(t, b)*comb(k0, u//2), comb(n, u))
        else:
            assert key[0] == "raw"
            _, h, a, b, i, j, k = key
            hub = i, a-i, b-i, h-a-b+i
            t = (n-h)//3
            orientations = factorial(h)//prod(factorial(r) for r in hub)
            raw[hub, t, j, k] = weight / (comb(n, h)*ways(t)*orientations)
    den = lcm(*(v.denominator for v in raw.values()))
    coeff = Counter()
    for (hub, t, j, k), value in raw.items():
        factor = value.numerator * (den // value.denominator)
        for left in range(t+1) if j == -1 else (j,):
            for right in range(t+1) if k == -1 else (k,):
                for x in range(max(0, left+right-t), min(left, right)+1):
                    w = x, left-x, right-x, t-left-right+x
                    v = [r+3*y for r, y in zip(hub, w)]
                    key = v[0]+v[1], v[0]+v[2], v[0]
                    coeff[key] += factor * prod(comb(z, r)*ways(y)
                                                for z, r, y in zip(v, hub, w))
    return constant, den, coeff


def same_label(a, b, meet, n):
    cells = meet, a-meet, b-meet, n-a-b+meet
    if sum(v % 2 for v in cells) != 1:
        return 0
    return factorial(n//2) // prod(factorial(v//2) for v in cells)


def cycle_prices(forms, n):
    from cut_transfer import rooted
    from joint_transfers import supports

    k = n//2
    constant, den, weights = contributions(forms, n)
    common = constant + F(n*sum(v*same_label(*p, n) for p, v in weights.items()), den)
    sizes = sorted({b for a, b, i in weights})

    @cache
    def transfer(s, h, alpha, mate):
        a = 2*s-alpha
        inside = h - (alpha+mate == 2)
        cross = 2*(s-h) - (alpha+mate == 1)
        outside = k+1-2*s+h - (alpha+mate == 0)
        assert min(inside, cross, outside) >= 0 and inside+cross+outside == k
        value = 0
        for b in sizes:
            for x in range(min(inside, b//2)+1):
                for y in range(max(0, b//2-x-outside), min(cross, b//2-x)+1):
                    z = b//2-x-y
                    meet = 2*x+y+(b%2)*mate
                    value += (weights[a, b, meet] * comb(inside, x)
                              * comb(cross, y) * comb(outside, z))
        return value

    types = 0
    maximum = {}
    first = {a for a, b, i in weights}
    for cycles in rooted(k+1):
        hist = supports(cycles)
        assert sum(hist.values()) == 2**(k+1)
        types += 1
        value = sum(count*transfer(s, h, alpha, mate)
                    for (s, h, alpha, mate, _), count in hist.items()
                    if 2*s-alpha in first)
        cost = common + F(n*(n-1)*value, den)
        square = cycles[0] == 2
        if square not in maximum or cost > maximum[square][0]:
            maximum[square] = cost, cycles
    return types, maximum


def obstruction(forms, residual, n):
    pairs = comb(n, 2)
    types, prices = cycle_prices(forms, n)
    low = prices[False][0]
    increment = max(F(0), prices[True][0]-low)
    values = {m: low+increment*F(3*(pairs-m), 2*pairs)+n**2*residual
              for m in range(pairs//3, pairs+1)}
    return values, types, prices
