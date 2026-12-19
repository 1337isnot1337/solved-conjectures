"""Exact checks for dimension-free coefficient stability. Python 3.10+."""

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


# Direct mixed discriminants over Gaussian integers. Every matrix in one
# tuple shares the displayed integer denominator.
ZERO = (0, 0)
ONE = (1, 0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def conj(a):
    return a[0], -a[1]


def scale(c, a):
    return c*a[0], c*a[1]


def norm(a):
    return a[0]**2 + a[1]**2


def total(xs):
    s = ZERO
    for x in xs:
        s = add(s, x)
    return s


def entry(i, j):
    return ONE if i == j else ZERO


def product(a, b):
    return [[total(mul(x, y) for x, y in zip(row, col))
             for col in zip(*b)] for row in a]


def gaussian_det(a):
    # Append one row at a time. The new inversions involve the last column.
    n = len(a)
    partial = {0: ONE}
    for row in a:
        nxt = {}
        for mask, c in partial.items():
            for j, x in enumerate(row):
                if mask >> j & 1:
                    continue
                key = mask | (1 << j)
                s = (-1)**((mask >> (j+1)).bit_count())
                nxt[key] = add(nxt.get(key, ZERO), scale(s, mul(c, x)))
        partial = nxt
    return partial[(1 << n)-1]


def tuple_data(n, rng, count):
    # Average the standard basis projections with those of count reflected
    # bases. Columns of hI-2vv* are orthogonal and have length h.
    idx = range(n)
    bases = [(1, [[entry(i, j) for j in idx] for i in idx])]
    den = count+1
    for _ in range(count):
        v = [(rng.randrange(1, 9), rng.randrange(-7, 8)) for i in idx]
        h = sum(norm(x) for x in v)
        mat = [[add(scale(h, entry(i, j)), scale(-2, mul(v[i], conj(v[j]))))
                for j in idx] for i in idx]
        bases.append((h*h, mat))
        den *= h*h
    a = [[[total(scale(den//((count+1)*d), mul(b[i][k], conj(b[j][k])))
                  for d, b in bases)
           for j in idx] for i in idx] for k in idx]
    return a, den


def check_ratio(ratio, v):
    # 1/(1-v/50) >= exp(v/50) in these small examples.
    check(0 <= v < 50 and ratio*(1-v/50) >= 1, (ratio, v))


def hermitian(n, rng, count):
    a, d = tuple_data(n, rng, count)
    idx = range(n)
    check(all(total(b[i][i] for i in idx) == (d, 0) for b in a), "trace")
    check(all(b[i][j] == conj(b[j][i])
              for b in a for i in idx for j in idx), "Hermitian")
    check(all(total(b[i][j] for b in a) == scale(d, entry(i, j))
              for i in idx for j in idx), "sum")
    ab = product(a[0], a[1])
    check(ab != product(a[1], a[0]), "commuting pair")
    if count == 2 and n >= 4:
        # An imaginary triple trace prevents simultaneous realification
        # by any unitary change of basis in this dimension.
        abc = product(ab, a[2])
        check(sum(abc[i][i][1] for i in idx) != 0, "real triple trace")
    v = Q(sum(norm(x) for b in a for row in b for x in row), d*d)-1
    # Inclusion-exclusion extracts [z_1 ... z_n] from a form of degree n.
    coeff = 0
    for mask in range(1, 1 << n):
        ids = [k for k in idx if mask >> k & 1]
        sub = [[total(a[k][i][j] for k in ids) for j in idx] for i in idx]
        det, im = gaussian_det(sub)
        check(im == 0 and det >= 0, (mask, det, im))
        coeff += (-1)**(n-len(ids))*det
    check_ratio(Q(coeff*n**n, factorial(n)*d**n), v)


def elementary(seq, k):
    c = [1] + [0]*k
    for x in seq:
        for j in range(k, 0, -1):
            c[j] += x*c[j-1]
    return c[k]


def stable_example(n, rng):
    # p=e_n(Lz)/binom(2n,n), where L stacks two row-stochastic circulants.
    # This is stable by differentiation of a product of linear forms.
    idx = range(n)
    rows = []
    for _ in range(2):
        w = [rng.randrange(1, 17) for i in idx]
        u = [Q(x, sum(w)) for x in w]
        rows.extend(u[j:]+u[:j] for j in idx)
    base = elementary([1]*(2*n), n)
    coeff = 0
    for mask in range(1, 1 << n):
        ids = [k for k in idx if mask >> k & 1]
        v = elementary([sum(b[k] for k in ids) for b in rows], n)
        coeff += (-1)**(n-len(ids))*v
    # In a uniform n-subset of 2n rows, a given pair occurs with
    # probability n(n-1)/(2n(2n-1)). Hence p_ii(1) follows from column i.
    u = n-1 - Q(n-1, 2*n-1)*sum(elementary(col, 2) for col in zip(*rows))
    check_ratio(coeff*n**n/(base*factorial(n)), u)


def main():
    rng = Random(6034)
    for n in range(3, 201):
        constants(n)
    print("Contraction constants passed in dimensions 3 through 200")
    for n in range(3, 6):
        elimination(n, rng, flat=True)
        for _ in range(6):
            elimination(n, rng)
    print("3 flat and 18 noncommuting elimination checks passed")
    for n in range(3, 9):
        for _ in range(5):
            scaling(n, rng)
    print("30 rational rescalings passed")
    for n in range(3, 7):
        for count in (1, 2):
            for _ in range(3):
                hermitian(n, rng, count)
    print("24 Gaussian-integer tuples passed, 9 with nonreal triple trace")
    for n in range(2, 7):
        for _ in range(3):
            stable_example(n, rng)
    print("15 elementary symmetric polynomials passed")


if __name__ == "__main__":
    main()
