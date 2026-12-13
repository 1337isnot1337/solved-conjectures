"""Finite checks for the fixed-boundary proof. Python standard library."""

from fractions import Fraction as F
from itertools import combinations
from math import cos, exp, factorial, fsum, log, pi, prod, sin


def require(ok):
    if not ok:
        raise ArithmeticError("fixed-boundary consistency check failed")


def determinant(a):
    """Integer elimination allowing zero pivots."""
    n = len(a)
    d = sign = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if k != pivot:
            sign *= -1
            a[k], a[pivot] = a[pivot], a[k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                t = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                require(t % d == 0)
                a[i][j] = t // d
        d = a[k][k]
    return sign * a[-1][-1]


def grid():
    # Clear the common positive denominators in the Schur complement.
    count = principal = 0
    end = 8
    for c in (3, 4, 5, 7):
        k = c - 1
        def entry(y, x):
            return (y * (end - x))**k - (end * max(0, y - x))**k
        for r in range(1, end):
            sub = list(combinations(range(1, end), r))
            for rows in sub:
                for cols in sub:
                    val = determinant([[entry(i, j) for j in cols] for i in rows])
                    count += 1
                    require(val >= 0)
                    if rows == cols:
                        principal += 1
                        path = (0,) + rows + (end,)
                        steps = prod(b-a for a, b in zip(path, path[1:]))
                        require(val == (end**(r-1) * steps)**k)
    return count, principal


def numbers(c, power, nmax):
    # v(t) = (power+1) t^power on the unit interval.
    # Compare monomial integration to the product recurrence.
    A = c*(power+1)
    result = [F(1)]
    degree = c-1
    term = F(1, factorial(degree))
    for n in range(1, nmax+1):
        term *= (power+1)**c
        degree += c*power
        term *= F(factorial(degree), factorial(degree+c))
        degree += c
        nxt = result[-1]*F((power+1)**c, prod(range(A*n, A*n+c)))
        require(term*factorial(c-1) == nxt)
        result.append(nxt)
    return result


def algebra():
    identities = pivots = 0
    for c in (3, 4, 6):
        for p in (2*c, 4*c, 9*c):
            d = p+c
            for power in (0, 1, p//c):
                g = numbers(c, power, 9)
                m = []
                for n, gn in enumerate(g):
                    z = d*(n+1)+2
                    value = gn*F(c**(c*n)*factorial(z-1), d**z)
                    # (U1) applied to the coefficient of index n at q = 3/2.
                    q = F(3, 2)
                    transformed = (gn*(c*q)**(c*n)*factorial(z-1)
                                   / (q**(c*n)*d**z))
                    require(value == transformed)
                    m.append(value)
                    identities += 1
                # Check the two Hankel forms by exact rational LDL elimination.
                for s in (0, 1):
                    h = [[m[i+j+s] for j in range(5)] for i in range(5)]
                    for i in range(5):
                        require(h[i][i] > 0)
                        pivots += 1
                        for j in range(i+1, 5):
                            for k in range(i+1, 5):
                                h[j][k] -= h[j][i]*h[i][k]/h[i][i]
                        ai = p*(i+s+1)+2
                        di = p*(2*i+s+1)+2
                        require(p*i+ai == 2*ai-p*s-p-2 == di)
    return identities, pivots


def contours():
    # Numerical checks only. Compute the tilted monomial weights by their
    # consecutive log ratios. The mesh is used after subtracting the value
    # of the real log amplitude at angle zero.
    count = 0
    for c in (3, 5, 9):
        p = 1024
        d, ell = p+c, p+c+2
        for power in (0, 1, p//c):
            A = c*(power+1)
            for x in (100, 240):
                q = x
                T = d*x*(q/x)**(c/d)
                logs = [0.]
                for n in range(1, int(3*q)+100):
                    logs.append(logs[-1]+fsum(log(q/(n+j/A)) for j in range(c)))
                peak = max(logs)
                weights = [(n, exp(t-peak)) for n, t in enumerate(logs)
                           if t > peak-80]
                total = fsum(w for n, w in weights)
                mu = fsum(w*n for n, w in weights)/total
                var = fsum(w*(n-mu)**2 for n, w in weights)/total
                require(0.5*q/c < var < 2*q/c)

                def integral(mesh):
                    terms = []
                    for j in range(mesh):
                        angle = pi*(j+0.5)/mesh
                        amp = exp(2*T*(sin(angle/(2*d))**2))
                        phase = ell*angle/d - T*sin(angle/d)
                        terms.append(amp*fsum(w*cos(angle*n+phase)
                                             for n, w in weights)/total)
                    return fsum(terms)/mesh
                u = integral(128)
                r = integral(256)
                require(abs(u-r) < 1.e-9)
                require(r > 0)
                # Check the minimum of the boundary exponent separately.
                q = x*(cos(pi/d)/cos(pi/c))**(d/p)
                T = d*x*(q/x)**(c/d)
                require(abs((c*cos(pi/c)*q - T*cos(pi/d))
                            + p*x*(cos(pi/d)**d/cos(pi/c)**c)**(1/p))
                        < 1.e-6)
                count += 1
    return count


if __name__ == "__main__":
    counts = (1, 25, 2100, 373500, 114435000)
    scaled = [v*(factorial(9)//factorial(2*i+1)) for i, v in enumerate(counts)]
    bad = determinant([[scaled[i+j] for j in range(3)] for i in range(3)])
    require(F(bad, factorial(9)**3) == F(-38875, 254016))
    print("grid minors and principal identities", *grid())
    print("moment normalizations and exact Hankel pivots", *algebra())
    print("numerical contour comparisons", contours())
