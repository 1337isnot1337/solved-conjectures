"""Finite checks of the Laurent and exponential identities in the proof."""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, lcm


def require(ok):
    if not ok:
        raise ArithmeticError("failed exact check")


def endpoint_expansions(d):
    # Bernoulli numbers with B_1 = -1/2.
    bern = [Q(1)]
    for n in range(1, 2*d + 1):
        bern.append(-sum(comb(n+1, k)*c for k, c in enumerate(bern)) / (n+1))
    phi = [Q(0)] + [-bern[k]/k for k in range(1, 2*d + 1)]
    require(phi[1:5] == [Q(1, 2), -Q(1, 12), 0, Q(1, 120)])

    @cache
    def exp_coeff(r, n):
        """Coefficient of z^n in exp(r Phi(z)) by differentiation."""
        if n == 0:
            return Q(1)
        return r*sum(k*phi[k]*exp_coeff(r, n-k) for k in range(1, n+1))/n

    # Independently invert v = z exp(-Phi(z)) by Lagrange inversion.
    @cache
    def c(i, v):
        if v == 0:
            return Q(1)
        return -Q(i, v)*sum(k*phi[k]*exp_coeff(v-i, v-k) for k in range(1, v+1))

    for i in range(d+1):
        for h in range(2*d+1):
            require(sum(c(i, v)*exp_coeff(i-v, h-v)
                        for v in range(h+1)) == int(h == 0))

    cols = 0
    for shift in range(d+1):
        pivots = set()
        for i in range(d+1):
            for j in range(d+1-i):
                cols += 1
                for v in range(i+j+d+1):
                    for u in range(i+j+d+1-v):
                        h, k = i+j-v-u, i-v-shift
                        require(-d <= h <= d and -3*d <= k <= d)
                        # In w^h t^k substitute t = g(p)/g(q), w = g(q).
                        require((k, h-k) == (i-v-shift, j-u+shift))
                        if h == i+j:
                            require((h, k) not in pivots and c(i, v)*c(j, u) == 1)
                            pivots.add((h, k))
    print("D", d, "inverse coefficients", c.cache_info().currsize, "shifted columns", cols)


def exponential_rows(m, n, top):
    # Partial fractions of 1 / product_h (X-h)^(n+1).
    # Their inverse Laplace transform has maximal Taylor order.
    size = (top+1)*(n+1)
    polys = []
    for h in range(top+1):
        row = [Q(1)] + [Q(0)]*n
        for k in range(top+1):
            if k != h:
                factor = [Q((-1)**v*comb(n+v, v), (h-k)**(n+1+v))
                          for v in range(n+1)]
                row = [sum(row[i]*factor[v-i] for i in range(v+1))
                       for v in range(n+1)]
        polys.append(row[::-1])

    for v in range(size):
        val = sum(comb(v, i)*h**(v-i)*a
                  for h, row in enumerate(polys)
                  for i, a in enumerate(row) if i <= v)
        require(val == int(v == size-1))

    mult = factorial(n)*lcm(*(x.denominator for row in polys for x in row))
    rows = []
    for j in range(top+1):
        row = []
        for h, poly in enumerate(polys):
            val = mult*sum(comb(j, r)*h**(j-r)*a*m**(i-r)/factorial(i-r)
                           for i, a in enumerate(poly) for r in range(min(i, j)+1))
            require(val.denominator == 1)
            row.append(val)
        for col, old in rows:
            row = [a-row[col]*b for a, b in zip(row, old)]
        pivot = next((i for i, x in enumerate(row) if x), None)
        require(pivot is not None)
        rows.append((pivot, [x/row[pivot] for x in row]))
    print("m", m, "degree", n, "Taylor order", size-1, "rank", len(rows))


if __name__ == "__main__":
    for degree in (2, 5, 9):
        endpoint_expansions(degree)
    for point, degree, frequency in ((1, 5, 2), (3, 6, 4), (8, 7, 5)):
        exponential_rows(point, degree, frequency)
