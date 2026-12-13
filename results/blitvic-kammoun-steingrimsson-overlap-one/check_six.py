"""Exact checks for the cubic transfer, its bounds and the packing law.

Standard library only. The proof of positivity for all indices is in TRANSFER.md.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial


def require(value):
    if not value:
        raise ArithmeticError("comparison failed")


def beta(i, j):
    """Integral of x^i (1-x)^j on [0,1]."""
    return F(factorial(i) * factorial(j), factorial(i + j + 1))


def phase(k):
    """C_+^k + C_-^k, from C^2-C+1/3=0."""
    u, v = F(2), F(1)
    for _ in range(k):
        u, v = v, v - u / 3
    return u


def insert(poly, previous):
    """Bi-polynomial for one application of (3) or the integral in (5).

    Keys for previous and result give powers of v and d. Set u=0.
    A monomial t^k s^l in the integrand has a primitive in t. Evaluate at
    v-C(d-s) and s+C(d-s), then perform the s integral by beta moments.
    """
    out = defaultdict(F)
    atom = previous is None
    for (p, ell), x in ({(0, 0): F(1)} if atom else previous).items():
        for j, y in enumerate(poly):
            degree = p + j + 1
            for i in range(degree + 1):
                z = F(x * y * comb(degree, i), degree) * phase(i + 2)
                if atom:
                    out[degree-i, i] += (-1)**i * z
                    if i == degree:
                        out[0, degree] -= z
                else:
                    out[degree-i, i+ell+1] += (-1)**i * z * beta(ell, i)
                    out[0, degree+ell+1] -= z * beta(ell+degree-i, i)
    return {k: v for k, v in out.items() if v}


def radial(poly, n):
    out = defaultdict(F)
    for (i, j), x in poly.items():
        out[i+j+3*n+2] += x * F(factorial(j), factorial(j+3*n+2))
    return {k: v for k, v in out.items() if v}


def direct(poly, series):
    """Independently integrate F(w,v-t) q(t) Y(w,t) over 0<t<v."""
    nxt = []
    for n in range(len(series)):
        out = defaultdict(F)
        for a in range(n+1):
            for i, x in series[n-a].items():
                for j, y in enumerate(poly):
                    out[i+j+3*a+2] += x*y*F(factorial(i+j), factorial(i+j+3*a+2))
        nxt.append({k: v for k, v in out.items() if v})
    return nxt


def test_transfer():
    count = 0
    polys = [(0,)*i + (1,) for i in range(17)] + [(1, 1, 2), (2, -3, 0, 1), (4, 0, -1)]
    for j, poly in enumerate(polys):
        series = [{3*n+1: F(1, factorial(3*n+1))} for n in range(9)]
        previous = None
        for _ in range(1 if j < 17 else 5):
            previous = insert(poly, previous)
            series = direct(poly, series)
            for n, exact in enumerate(series):
                require(radial(previous, n) == exact)
                count += 1
    return count


def test_bounds():
    # log 2 = 2 atanh(1/3). The first four terms are a lower bound.
    lo = 2 * sum(F(1, (2*j+1)*3**(2*j+1)) for j in range(4))
    rt = F(173, 100)
    require(lo > F(693, 1000) and rt*rt < 3)
    c = 5*(1-lo)
    contraction = c/(3*rt)
    err = c/(54*(1-contraction))
    vertical = (F(1, 10)-F(1, 54))/F(5, 16)
    require(vertical == F(176, 675))
    require(0 < contraction < F(3, 10))
    require(err < F(41, 1000) < F(43, 1000) < vertical/6)
    return err, vertical/6


def counts(n):
    # Positive extension-count rows of ROWS.md for a=b=1, c=3.
    row = [1]
    out = [1]
    for i in range(n):
        nxt = [0]*(len(row)+1)
        for k, mult in enumerate(row):
            for ell in range(k+2):
                nxt[ell] += mult*(5*i+5-k)*(ell+1)*comb(k+3-ell, 2)
        row = nxt
        out.append(sum(row))
    return out


def packing(n):
    # Chain integral. Y_1=x^4/24, Y_{j+1}=I^3[x(1-x)Y_j].
    poly = {4: F(1, 24)}
    B = [F(1)]
    for j in range(1, n+2):
        volume = sum(a*beta(k, 1) for k, a in poly.items())
        B.append(factorial(3*j+1)*volume)
        nxt = defaultdict(F)
        for k, a in poly.items():
            for h, sign in [(1, 1), (2, -1)]:
                nxt[k+h+3] += a * sign * F(factorial(k+h), factorial(k+h+3))
        poly = nxt
    raw = counts(n)
    require(raw[:3] == [1, 25, 2100])
    z = F(1)
    for i, count in enumerate(raw):
        require(30*z*B[i+1] == count)
        require(30*z == F(factorial(5*i+6), factorial(3*i+4)))
        z *= F(5**5, 3**3) * (i+2) * (i+F(11, 5))
        for j in range(3):
            z *= (i+F(7+j, 5))/(i+F(5+j, 3))
    return B


def pivots(moments):
    total = 0
    for shift in [0, 1]:
        n = (len(moments)+1-shift)//2
        m = [[moments[i+j+shift] for j in range(n)] for i in range(n)]
        for i in range(n):
            require(m[i][i] > 0)
            total += 1
            for j in range(i+1, n):
                coeff = m[j][i] / m[i][i]
                for k in range(i+1, n):
                    m[j][k] -= coeff*m[i][k]
    return total


if __name__ == "__main__":
    print("Polynomial transfer identities:", test_transfer())
    print("Vertical error upper and main lower bounds:", *test_bounds())
    seq = packing(18)
    print("Restored integer moments:", len(seq)-1)
    print("Strict compact-law Hankel pivots:", pivots(seq))
