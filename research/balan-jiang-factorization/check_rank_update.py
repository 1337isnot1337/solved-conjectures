"""Exact checks for the regular-norm rank theorem and its comparison argument."""

from fractions import Fraction as Q
from itertools import product


def add(a, b, multiplier=1):
    return [(a[i] if i < len(a) else 0) + multiplier * (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def evaluate(a, x):
    y = 0
    for c in reversed(a):
        y = y * x + c
    return y


def kernels():
    # Coefficients of T_j(1-2x) and independent Taylor/Fejer descriptions.
    t = [[1], [1, -2]]
    count = 0
    for m in range(2, 33):
        a = add([2 * v for v in t[-1]], [0] + t[-1], -4)
        a = add(a, t[-2], -1)
        assert a[0] == 1
        t.append(a)
        for j in range(m):
            assert a[j+1] * (j+1) * (2*j+1) == -2 * (m*m-j*j) * a[j]
        f = [Q(-v, 2 * m**2) for v in a[1:]]
        trigonometric = [m]
        for j in range(1, m):
            trigonometric = add(trigonometric, t[j], 2 * (m-j))
        assert [m*m * v for v in f] == trigonometric
        scaled = [v * Q(-1, m*m)**j for j, v in enumerate(f)]
        assert scaled[0] == 1 and scaled[1] >= Q(1, 4) and min(scaled) >= 0
        for x in (Q(0), Q(1, m*m), Q(1, 3), Q(1, 2), Q(1)):
            assert 0 <= evaluate(f, x) <= 1
            for v in (Q(1, 7), Q(1), Q(6)):
                assert evaluate(scaled, v)**4 >= (1+v/4)**4
                # The divided difference is a polynomial. Evaluate it
                # without cancellation by the expansion of x^j - (-t)^j.
                z = -v / (m*m)
                q = evaluate(f, z)
                numerator = evaluate(f, x)
                div = sum(f[j] * sum(x**i * z**(j-1-i) for i in range(j))
                          for j in range(1, len(f)))
                assert (x-z) * div == numerator - q
                assert (x-z) * div * sum(numerator**i * q**(3-i)
                                          for i in range(4)) == numerator**4-q**4
                count += 1
    return count


def inverse():
    # exp(theta) is rational. No floating point evaluations of sinh.
    count = 0
    for p in range(2, 18):
        n = 4*p
        z = 1 + Q(4, 3*p)
        t = z + 1/z - 2
        assert 1 <= t * p*p <= 2
        h = [z**i - z**(-i) for i in range(n+2)]
        for j in range(3*p+1, 7*p//2+2):
            x = [h[min(i, j)] * h[n+1-max(i, j)] / (h[1] * h[n+1])
                 for i in range(n+2)]
            assert x[0] == x[-1] == 0
            for i in range(1, n+1):
                assert (t+2) * x[i] - x[i-1] - x[i+1] == int(i == j)
                if p <= 2*i and i <= p:
                    assert x[i] > Q(p, 10000)
                count += 1
    return count


def transitions():
    # Omit the factor 2^(-1/2) per step. Each integer column is the
    # result of applying the individual two-coordinate mixing steps.
    count = 0
    for p in range(1, 8):
        d = 2**p
        for j in range(d):
            v = [int(i == j) for i in range(d)]
            for bit in range(p):
                stride = 1 << bit
                for i in range(d):
                    if not i & stride:
                        a, b = v[i], v[i+stride]
                        v[i], v[i+stride] = a+b, a-b
                assert sum(z*z for z in v) == 2**(bit+1)
            for i, x in enumerate(v):
                assert x == (-1)**((i & j).bit_count())
                count += 1
    return count


def invert(a):
    n = len(a)
    rows = [list(map(Q, a[i])) + [Q(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        assert rows[i][i] > 0
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [a-b*rows[j][i] for a, b in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def rank(a):
    rows = [list(map(Q, row)) for row in a]
    r = 0
    for i in range(len(rows[0])):
        p = next((p for p in range(r, len(rows)) if rows[p][i]), None)
        if p is None:
            continue
        rows[p], rows[r] = rows[r], rows[p]
        for j in range(r+1, len(rows)):
            q = rows[j][i]/rows[r][i]
            rows[j] = [a-q*b for a, b in zip(rows[j], rows[r])]
        r += 1
    return r


def ranks():
    count = 0
    for h, m, d in product((4, 8, 12), (2, 5, 13), (1, 2)):
        n = h*d
        def entry(i, j, cut):
            if i == j:
                return 1 + 2*m*m
            if cut and min(i, j) < n//2 <= max(i, j):
                return 0
            return -m*m if abs(i-j) == d else 0
        a, b = [[[entry(i, j, cut) for j in range(n)]
                 for i in range(n)] for cut in (False, True)]
        for x, y in ((a, b), (invert(a), invert(b))):
            assert rank([[x[i][j]-y[i][j] for j in range(n)] for i in range(n)]) == 2*d
            count += 1
    return count


if __name__ == "__main__":
    assert __debug__
    print(kernels(), "polynomial and divided-difference evaluations")
    print(inverse(), "Dirichlet inverse entries")
    print(transitions(), "Hadamard product entries")
    print(ranks(), "update ranks before and after inversion")
