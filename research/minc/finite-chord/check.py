"""Rational checks for the finite-order chord and trace estimates. Python 3.10+."""

from fractions import Fraction as Q
from math import factorial
from random import Random


from check_stability import check, constants, diag, elimination, plus, scaling


def poly(a, b):
    """Direct permanent polynomial of a + t b by row insertion."""
    n = len(a)
    p = {0: [Q(1)]}
    for i in range(n):
        out = {}
        for mask, vals in p.items():
            for j in range(n):
                bit = 1 << j
                if mask & bit:
                    continue
                d = out.setdefault(mask | bit, [Q(0)] * (i+2))
                for k, v in enumerate(vals):
                    d[k] += a[i][j] * v
                    d[k+1] += b[i][j] * v
        p = out
    return p[(1 << n) - 1]


def chord(n, rng):
    j = [[Q(1, n)] * n for _ in range(n)]
    a = diag([Q(0)] * n)
    steps = rng.randrange(1, 3*n)
    for _ in range(steps):
        for i, k in enumerate(rng.sample(range(n), n)):
            a[i][k] += Q(1, steps)
    b = plus(a, j, -1)
    v = sum(x*x for u in b for x in u)
    d = Q(factorial(n), n**n)
    c = [u/d for u in poly(j, b)]
    check(c[0] == 1 and c[1] == 0, n)
    check(c[2] == Q(n, 2*(n-1))*v, n)
    check(c[3] == Q(2*n*n, 3*(n-1)*(n-2))*sum(x**3 for u in b for x in u), n)
    p = sum(c)
    check(p*(1-v/50) >= 1, n)
    check(sum(x/32**k for k, x in enumerate(c))**32 <= p, n)


def differences():
    entries = []
    for n in range(4, 10):
        a3 = Q(n*n, (n-1)*(n-2))
        a4 = a3 * Q(n, n-3)
        gap = 32*Q(n+1, 50*n-46) - Q(n, 2*(n-1)) - a3/48 - a4/40
        entries.append(240*(n-1)*(n-2)*(n-3)*(50*n-46)*gap)
    for x in (11104, 156416, 240760, 139416, 27120, 0):
        check(entries[0] == x, entries)
        entries = [b-a for a, b in zip(entries, entries[1:])]
    check(Q(160, 69) <= Q(61, 40)**2, "square root")
    check(Q(91, 10)*Q(11, 4)**2 < 69, "Euler bound")
    check(Q(69*1024, 8*955) < Q(28, 3), "quadratic bound")


if __name__ == "__main__":
    rng = Random(6034)
    differences()
    for n in range(3, 201):
        constants(n)
    print("Scalar comparisons passed")
    for n in range(3, 6):
        elimination(n, rng, flat=True)
        for _ in range(6):
            elimination(n, rng)
    print("3 flat and 18 noncommuting elimination checks passed")
    for n in range(3, 9):
        for _ in range(5):
            scaling(n, rng)
            chord(n, rng)
    print("30 rescalings and 30 permanent polynomials passed")
