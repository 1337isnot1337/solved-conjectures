"""Exact finite check for a polynomial prefix cutoff."""
from fractions import Fraction as F
from functools import cache
from math import comb, lcm, isqrt


@cache
def moment(n):
    return F(1) if n == 0 else moment(n-1) * F(2*n, 2*n+1)


def projected(k, g):
    # Coefficients in ascending positive powers of 1-x.
    p = [F(0)] * (k + len(g))
    for i in range(k+1):
        a = (-1)**i * comb(k, i) * comb(k+i, i)
        for j, b in enumerate(g):
            p[i+j] += F(a*b, (i+j+1)*comb(i+j, i))
    return p


def residual(g, modes):
    value = sum(a*b * moment(i+j+1)/(i+j+1)
                for i, a in enumerate(g) for j, b in enumerate(g))
    for k, p in enumerate(modes):
        value -= (2*k+1) * sum(a*b * moment(i+j+2)
                               for i, a in enumerate(p) for j, b in enumerate(p))
    assert value >= 0
    return value


def model(g, d):
    p = [projected(k, [1]) for k in range(d)]
    q = [projected(k, g) for k in range(d)]
    loss = residual([1], p) * residual(g, q)
    # Round up the square root.
    M = 10**9
    tail = F(1 + isqrt((M*M*loss.numerator)//loss.denominator), M)
    n = d+len(g)-1
    W = [[F(0)]*n for _ in range(n)]
    for k in range(d):
        sign = F((-1)**k*(2*k+1), 2)
        for i, a in enumerate(p[k]):
            for j, b in enumerate(q[k]):
                W[i][j] += sign*a*b
                W[j][i] += sign*a*b
    A = [[sum(moment(i+k+2)*W[k][j] for k in range(n))
          for j in range(n)] for i in range(n)]
    return A, tail

def derivative(b):
    n = len(b)-1
    g = [F(0)] * n
    for i in range(n):
        a = n * (b[i] - b[i+1]) * comb(n-1, i)
        for j in range(i+1):
            g[n-1-i+j] += a * (-1)**j * comb(i, j)
    return g

def characteristic(A):
    """Return the coefficients of det(xI-A) in descending order."""
    poly = [1]
    for j, row in enumerate(A):
        # Border the leading j by j principal submatrix M by column u and row v.
        # Multiply its polynomial by x-a_jj-v (xI-M)^(-1) u at infinity.
        v = row[:j]
        u = [a[j] for a in A[:j]]
        coeff = [1, -row[j]]
        for step in range(j):
            coeff.append(-sum(b * c for b, c in zip(v, u)))
            if step + 1 < j:
                u = [sum(b * c for b, c in zip(a, u)) for a in A[:j]]
        poly = [sum(b * c for b, c in zip(poly, reversed(coeff[:k+1])))
                for k in range(j + 2)]
    return poly


def eigenbounds(A, mesh=10**7):
    """Upper bound the sum of positive eigenvalues after the first one."""
    n = len(A)
    den = lcm(*(a.denominator for row in A for a in row))
    poly = characteristic([[int(den * a) for a in row] for row in A])
    poly = [a * den**(n-i) * mesh**i for i, a in enumerate(poly)]

    @cache
    def count(t):
        # Descartes is exact because the polynomial has only real roots.
        p = poly.copy()
        # Taylor shift by t in place, descending coefficient order.
        for j in range(n):
            for i in range(1, n + 1 - j):
                p[i] += t * p[i-1]
        signs = [a > 0 for a in p if a]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    def upper(k):
        # Smallest nonnegative integer at least mesh times the k-th largest root.
        lo, hi = 0, mesh
        assert count(lo) >= k > count(hi)
        while hi - lo > 1:
            m = (lo + hi) // 2
            if count(m) >= k:
                lo = m
            else:
                hi = m
        return hi

    return F(sum(upper(k) for k in range(2, count(0)+1)), mesh)

def verify():
    # Bernstein coefficients from constant through degree 12.
    b = [F(v, 100) for v in [100]*7 + [49, 32, 51, 2, 10, 0]]
    assert len(b) == 13 and b[-1] == 0 and all(0 <= v <= 1 for v in b)
    A, tail = model(derivative(b), 28)
    trace = sum(row[i] for i, row in enumerate(A))
    extra = eigenbounds(A)
    assert len(A) == 39
    assert F("0.5637619700") < trace < F("0.5637619701")
    assert tail == F("0.004356243")
    assert extra == F("0.0341322")
    lower = trace - 2*extra - tail
    assert lower > F("0.4911413") and F(14, 11)*lower**2 > F("0.307")
    print("Verified the prefix bound 0.307 using a 39 by 39 rational matrix.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this verifier without -O")
    verify()
