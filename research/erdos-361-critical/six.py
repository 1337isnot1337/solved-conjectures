"""Rational arithmetic and small cyclic groups for SIX.md."""

from fractions import Fraction as F
from math import ceil, lcm

from gaps import cover, phi, support

X = F(56, 9)
LOW = F(16, 45)
HIGH = F(13, 27)


def prefix(z):
    return max(phi(X, z), phi(X-5, z)/9, phi(X-6, z)/17)


def supports():
    assert not list(support(6, 6, 5, 26))
    for c, t in support(6, 6, 3, 16):
        assert c in {(1, 9), (1, 15)} and t == 8
    for c, t in support(6, 6, 3, 17):
        assert c in {(1, 2), (1, 16)}
    # At most eight terms suffice, with at least three nonzero terms.
    for v in range(2, 13):
        words = {(i+v*j) % 13 for i in range(9) for j in range(9)
                 if 3 <= i+j <= 8}
        assert len(words) == 13


def mixed():
    cases = set()
    for j, l, beta, slope in [(4, 4, F(2, 27), F(1, 10)),
                               (3, 6, F(2, 27), F(1, 10)),
                               (5, 3, F(1, 15), F(1, 11)),
                               (4, 5, F(1, 15), F(1, 11))]:
        assert 2*F(1, 9)-F(2, 48) >= F(3, 17)
        assert 2*beta-F(2, 48) >= slope
        assert j*F(3, 17)+l*slope > 1
        for d in range(9, 48):
            if lcm(*range(1, 9), 11) % d == 0:
                continue
            p = max(2 if d == 9 else 3, min(2*d//9-1, ceil(F(3*d, 17))))
            q = max(1, min(int(2*d*beta)-1, ceil(d*slope)))
            for u in range(p, d):
                for v in range(q, u):
                    if j*u+l*v+2 <= d:
                        cases.add((j, l, d, u+1, v+1))
    assert cases == {
        (4, 4, 18, 4, 2), (4, 4, 19, 4, 2), (4, 4, 26, 5, 3),
        (3, 6, 17, 4, 2), (3, 6, 18, 4, 2), (3, 6, 19, 4, 2),
        (3, 6, 26, 5, 3), (4, 5, 19, 4, 2)
    }
    return len(cases)


def forbidden():
    # Choose one affine lower bound for each interval.
    for lo, hi, beta, use_extra in [
        (LOW, F(7, 18), F(2, 27), False),
        (F(7, 18), F(25, 54), F(2, 27), True),
        (F(25, 54), F(1, 2), F(1, 15), True),
    ]:
        for b in (lo, hi):
            w = (F(2, 3)-b-prefix(1-2*b))/5 if use_extra else F(1, 9)-b/6
            assert w >= beta*(1-b)
    for lo, hi, slope, empty in [
        (LOW, F(25, 63), F(1, 4), False),
        (F(25, 63), F(4, 9), F(8, 33), False),
        (F(4, 9), F(41, 90), F(5, 21), False),
        (F(41, 90), F(25, 54), F(5, 21), True),
        (F(25, 54), HIGH, F(3, 13), True),
    ]:
        for b in (lo, hi):
            if empty:
                assert 1-2*b <= F(4, 9)-LOW
            assert slope*b + (0 if empty else prefix(1-2*b)) <= F(1, 9)


def last_gap():
    p = prefix(LOW)
    h = F(2, 3)-5*p
    assert h > F(57, 100) and 2*(h-LOW) > LOW
    assert LOW+1-2*h < F(2, 9) and LOW+1-F(2, 3)-h < F(1, 8)
    e = HIGH
    z = (1-e-F(2, 15)+p)*5/4
    m = (F(2, 3)-e)/5-p
    lower, upper = z-m, e+m
    assert lower < upper and m > 0
    # If a point u survives, so do all its positive multiples until the gap.
    intervals = [(e/3, LOW/2), (e/2, LOW)]
    for i in range(1, 40):
        for j in range(3, 13):
            lo, hi = (X-j*upper)/i, (X-j*lower)/i
            intervals = [(s, t) for a, b in intervals
                         for s, t in ((a, min(lo, b)), (max(a, hi), b))
                         if s <= t]
    assert not intervals


if __name__ == "__main__":
    print("Small Q rectangles:", cover(6, 8, F(6), F(7), F(1, 4), F(1, 2)))
    supports()
    print("Mixed window cases:", mixed())
    forbidden()
    last_gap()
    print("OK")
