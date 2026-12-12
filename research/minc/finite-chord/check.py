"""Rational checks for the finite-order chord and trace estimates. Python 3.10+."""

from fractions import Fraction as Q
from itertools import permutations
from math import factorial
from random import Random


def check(test, data):
    if not test:
        raise ArithmeticError(data)


def diag(xs):
    return [[x if i == j else Q(0) for j in range(len(xs))]
            for i, x in enumerate(xs)]


def plus(a, b, weight=1):
    return [[x + weight * y for x, y in zip(u, v)] for u, v in zip(a, b)]


def times(a, b):
    return [[sum(x * y for x, y in zip(u, v)) for v in zip(*b)] for u in a]


def trace(a):
    return sum(u[i] for i, u in enumerate(a))


def trace2(a):
    return sum(a[i][j] * a[j][i] for i in range(len(a)) for j in range(len(a)))


def inverse(a):
    n = len(a)
    aug = [u + v for u, v in zip(a, diag([Q(1)] * n))]
    det = Q(1)
    for i in range(n):
        pivot = aug[i][i]
        check(pivot > 0, (a, i))
        det *= pivot
        aug[i] = [x / pivot for x in aug[i]]
        for j in range(n):
            if j != i:
                aug[j] = [x - aug[j][i] * y for x, y in zip(aug[j], aug[i])]
    return [row[n:] for row in aug], det


def determinant2(a, b):
    """Coefficients through t^2 of det(a + t b) by the permutation definition."""
    n = len(a)
    out = [Q(0)] * 3
    for p in permutations(range(n)):
        sign = (-1) ** sum(p[i] > p[j] for j in range(n) for i in range(j))
        c, d, e = Q(sign), Q(0), Q(0)
        for i, j in enumerate(p):
            x, y = a[i][j], b[i][j]
            c, d, e = x*c, x*d + y*c, x*e + y*d
        out[0] += c
        out[1] += d
        out[2] += e
    return out


def diag_hessian(c):
    return (c[1] / c[0]) ** 2 - 2 * c[2] / c[0]


def projections(n, rng):
    """Trace-one PSD tuple, summing to I, from two rational orthonormal bases."""
    v = [rng.randrange(1, 10) for _ in range(n)]
    eye = diag([Q(1)] * n)
    den = sum(x*x for x in v)
    rows = plus(eye, [[Q(2*x*y, den) for x in v] for y in v], -1)
    for i, u in enumerate(rows):
        yield plus(diag([x / 2 for x in eye[i]]), [[x*y/2 for x in u] for y in u])


def elimination(n, rng, flat=False):
    r = n - 1
    eye = diag([Q(1)] * n)
    raw = [1] * n if flat else [rng.randrange(1, 41) for _ in range(n)]
    if not flat and len(set(raw)) == 1:
        raw[0] += 1
    xs = [Q(i, sum(raw)) for i in raw]
    x = diag(xs)
    m = plus(eye, x, -1)
    hs = [z / (1-z) for z in xs]
    h = diag([z / sum(hs) for z in hs])
    s = list(projections(n, rng))
    s[0] = plus(s[0], s.pop())

    # Parent matrices are M^(1/2) S_i M^(1/2) and X. Simultaneous
    # similarity lets us use M S_i and X to keep all entries rational.
    if not flat:
        check(any(times(x, a) != times(a, x) for a in s), (n, xs))
    v = trace2(x) - Q(1, n)
    parent = trace2(x) - 1
    child = Q(-1)
    lhs = Q(n, r) * v
    rhs = Q(0)
    for a in s:
        b = times(m, a)
        parent += diag_hessian(determinant2(eye, b))
        # The coefficient linear in z in det(M+tB+zX).
        coeff = [Q(0)] * 3
        for j in range(n):
            keep = [i for i in range(n) if i != j]
            minor_m = [[m[u][w] for w in keep] for u in keep]
            minor_b = [[b[u][w] for w in keep] for u in keep]
            z = determinant2(minor_m, minor_b)
            coeff = [u + xs[j] * w for u, w in zip(coeff, z)]
        child += diag_hessian(coeff)
        t = plus(a, eye, -Q(1, r))
        lhs += trace2(times(m, t))
        rhs += trace2(t) - 2*trace(times(h, times(t, t))) + trace(times(h, t))**2
    check((parent, child) == (lhs, rhs), (n, parent, child, lhs, rhs))
    eta, bound = constants(n)
    check(parent <= (1+eta)*child + bound*v, (n, xs))


def scaling(n, rng):
    a = list(projections(n, rng))
    eye = diag([Q(1)] * n)
    y = [Q(rng.randrange(6, 16), 10) for _ in range(n)]
    r = diag([Q(0)] * n)
    for ai, yi in zip(a, y):
        r = plus(r, ai, yi)
    ri, det = inverse(r)
    ratio = det
    loss = Q(0)
    for ai, yi in zip(a, y):
        ratio /= yi
        # ||A_i - A_i^(1/2) D_i A_i^(1/2)||_F^2 by cyclicity of trace.
        loss += trace2(times(ai, plus(eye, ri, -yi)))
    check(ratio >= 1, ratio)
    # Lower bound 2 log(ratio) by positive terms of the atanh series.
    z = (ratio - 1) / (ratio + 1)
    check(loss <= 4 * sum(z**j / j for j in range(1, 16, 2)), (loss, ratio))


def constants(n):
    eta = Q(1) if n == 3 else Q(2, (n-2)*(n+1))
    b = (1 + eta) * Q(n, n-1)
    d = eta * n * (n-2)
    coeff = Q(n, n-1) + Q(n-2, n) * (1 + 2*b + (1+b+n*eta)**2/(d-1))
    want = Q(12) if n == 3 else Q(n*(8*n*n - 7*n - 2), (n-2)*(n-1)*(n+1))
    check(coeff == want, n)
    c = Q(n+1, 48*(n-1))
    prev = Q(1, 12) if n == 3 else Q(n, 48*(n-2))
    check(c * (1+eta) == prev and c * coeff <= Q(1, 2), n)
    return eta, coeff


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
