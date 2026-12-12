#!/usr/bin/env python3
"""Rational checks of the two-edge examples in exchange.md."""
from fractions import Fraction as Q
from math import isqrt


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def gram(x):
    return [[dot(a, b) for b in x] for a in x]


def reflection(v):
    c = Q(2, dot(v, v))
    return [[Q(i == j) - c*a*b for j, b in enumerate(v)]
            for i, a in enumerate(v)]


def det(a):
    a = [row[:] for row in a]
    ans = Q(1)
    for j, row in enumerate(a):
        # The tested matrices are positive definite.
        assert row[j] > 0
        ans *= row[j]
        for dest in a[j+1:]:
            if not dest[j]:
                continue
            scalar = dest[j]/row[j]
            for k in range(j, len(a)):
                dest[k] -= scalar*row[k]
    return ans


def extended_det(a, h):
    return det([[z+h*h for z in row] for row in a])


def example(s, free, phase):
    q = 2*s + int(free)
    change = reflection(list(range(1, q+1)))
    assert gram(change) == eye(q)
    # A common line of the old and new coordinate planes would force
    # a reflected basis vector parallel to a standard basis vector.
    assert all(max(map(abs, row)) < 1 for row in change)
    if free:
        b = isqrt(q)
        assert q == b*b
        centers = reflection([1]*(q-1)+[1-b])[:-1]
        assert all(sum(row) == 0 for row in centers)
    else:
        centers = eye(2*s)
    assert gram(centers) == eye(2*s)
    assert all(any(centers[2*i][j] or centers[2*i+1][j] for j in range(q))
               for i in range(s))

    # Independent rational points on each circle, represented by rows.
    def point(i):
        t = Q(i+phase, i+1)
        return [(1-t*t)/(1+t*t), 2*t/(1+t*t)]

    common = []
    for i in range(s):
        common.append([Q(0)]*(2*i)+point(i)+[Q(0)]*(2*(s-i-1)+2*q))
    old = []
    new = []
    radius = Q(4, 3)
    for j in range(q):
        old.append([Q(0)]*(2*s+2*j)+[radius*z for z in point(j+s)]
                   +[Q(0)]*(2*(q-j-1)))
        new.append([row[j] for row in centers] +
                   [a*z for a in change[j] for z in point(j+s)])
    g, before = gram(common+new), gram(common+old)
    assert det(g) == 2**s
    assert det(before) == radius**(2*q)
    if free:
        for h in (Q(1), Q(3, 5)):
            assert extended_det(g, h) == 2**s*(1+h*h*(2*s+q))
            assert extended_det(before, h) == radius**(2*q)*(1+h*h*(s+q/radius**2))
        # An unpinned volume is obtained by subtracting the last point.
        for points, desired in [(new, 2**s*(2*s+q)),
                                (old, radius**(2*q)*(s+q/radius**2))]:
            diffs = [[a-b for a, b in zip(row, points[-1], strict=True)]
                     for row in common+points[:-1]]
            assert det(gram(diffs)) == desired


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    for phase in (-1, 0, 3):
        for s in (1, 2, 4):
            example(s, False, phase)
        example(4, True, phase)
    print("Passed 12 rational instances of the sharpness constructions.")
