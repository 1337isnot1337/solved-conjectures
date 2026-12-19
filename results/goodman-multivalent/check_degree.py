"""Finite exact checks of identities in the large-degree argument.

These are algebraic tests. They neither test univalence nor supply a cutoff.
"""
from fractions import Fraction as F
from math import comb


def power(u, exponent):
    # Coefficients of an integer power via logarithmic differentiation.
    assert u[0] == 1
    result = [F(1)]
    for m in range(1, len(u)):
        result.append(sum(F((exponent + 1) * j - m, m) * u[j] * result[m - j]
                          for j in range(1, m + 1)))
    return result


def check_quotient(u):
    """Expand F in two variables and compare to a triangular system for P."""
    nmax = len(u)
    powers = [power(u, i) for i in range(nmax + 1)]
    tested = 0
    for p in range(1, nmax):
        minus = power(u, -p - 1)
        second = [(-1)**m * sum((j + 1) * u[j] * minus[m - j]
                                for j in range(m + 1)) for m in range(nmax)]
        # Divide by (f(z)-f(-w))/(z+w).
        coeff = {}
        for m in range(nmax):
            for i in range(m + 1):
                j = m - i
                value = powers[p + 1][i] * second[j]
                for a in range(i + 1):
                    for b in range(j + 1):
                        if a + b:
                            value -= (-1)**b * u[a + b] * coeff[i - a, j - b]
                coeff[i, j] = value
            assert sum((-1)**b * coeff[m - b, b] for b in range(m + 1)) == int(m == 0)
        for k in range(1, p + 1):
            poly = [F(0)]
            for i in range(1, p + 1):
                poly.append(int(i == k) - sum(poly[t] * powers[t][i - t]
                                               for t in range(1, i)))
            for n in range(p + 1, nmax + 1):
                direct = sum(poly[t] * powers[t][n - t] for t in range(1, p + 1))
                s, d = n - p, p - k
                divided = sum((-1)**b * coeff[s + b, d - b] for b in range(d + 1))
                assert direct == (-1)**d * divided
                tested += 1
    return tested


def majorant(j, k):
    return F(k, j) * comb(2 * j, j - k)


def check_split(limit):
    """Use the Koebe initial segment H(v/(1+tau*v)^2) for the two times."""
    count = 0
    for tau in (F(1, 2), F(2, 3)):
        for k in range(1, limit + 1):
            prefix = {}
            prev = {}
            for j in range(k, limit + 1):
                prefix[j] = sum(majorant(r, k) * (-tau)**(j - r) * comb(j + r - 1, j - r)
                                for r in range(k, j + 1))
                assert prefix[j] > 0
                prob = {i: prefix[i] * tau**(j - i) * majorant(j, i) / majorant(j, k)
                        for i in range(k, j + 1)}
                assert sum(prob.values()) == 1
                for i in prev:
                    assert prob[i] / prev[i] == tau * (j*j - k*k) / (j*j - i*i)
                    count += 1
                prev = prob
    return count


if __name__ == "__main__":
    q = F(3, 80)
    assert F(65, 64) * q / (1 - q) < F(1, 8)
    assert F(65, 64) * F(3, 2) * ((1 + q) / (1 - q)**3 - 1) < F(2, 5)
    assert F(65, 64) * 2 * ((1 + 4*q + q*q) / (1 - q)**4 - 1) < F(3, 4)
    assert 2 * F(200, 199)**2 < F(200, 64) - 1
    cases = [list(range(1, 15)), [1] + [(7*i*i + 3*i) % 13 - 6 for i in range(1, 14)]]
    columns = sum(check_quotient(u) for u in cases)
    ratios = check_split(30)
    print(f"Band constants passed. Checked {columns} multipliers and {ratios} ratios.")
