"""Rational endpoint checks and small-order audits for all-singletons.md."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, isqrt


def check(ok):
    if not ok:
        raise ValueError("bound failed")


def neg_exp(x):
    """Rational upper bound for exp(-x), x >= 0."""
    x = F(x)
    check(x >= 0)
    if x >= 200:
        return F(10, 27) ** 200
    t = F(1)
    s = t
    for j in range(1, 251):
        t *= x / j
        s += t
    return 1 / s


def gaussian_tail(a, b):
    """Upper bound for integral of y^2 exp(-a y^2) beyond b."""
    a, b = F(a), F(b)
    return (b / (2 * a) + 1 / (4 * a * a * b)) * neg_exp(a * b * b)


def exp_lower(x):
    """Rational lower bound for exp(-x), 0 <= x <= 20."""
    x = F(x)
    check(0 <= x <= 20)
    t = F(1)
    s = t
    for j in range(1, 66):
        t *= x / j
        s += t
    return 1 / (s + t * x / 66 / (1 - x / 67))


def root(x):
    """Square root rounded down to six decimal places."""
    return F(isqrt(int(x * 10**12)), 10**6)


def endpoints():
    lo, hi = F("3.14"), F(22, 7)  # pi bounds
    check(4 * hi**2 < 40)
    check(F(3, 250) + F(180, 250**2) / exp_lower(F(120, 250))
          < exp_lower(F(80, 250)) / 40)
    check(F(299, 600) > F("0.49"))
    check(1 - F(2, 300) > F("0.99"))
    check((2 * lo - F("0.01")) / 2 > 3)
    check((2 * lo - F("0.01")) * F(9, 10) > F("5.64"))
    check(F("0.49") * F("5.64")**2 / 250 > F(1, 18))
    check(2 * hi * 18 < 114)
    check(F(20, 1) / F("0.09")**2 < 2500)
    check(F("0.81") * 9 / 250 > F(1, 35))
    check(F("0.81") * F("5.64")**2 / 250 > F(1, 10))
    check(F(1, 3 * 8 * 100**2) >= F(1, 250000))

    # Large energy. Scale the error by lambda^(3/2).
    lam, n = 1000, 10**33
    check(n + F(2, 3) * n**3 < 10**100)
    check((1 - F(2 * lam + 1, 48 * lam)) * (1 - F(1, 6 * lam))**2 / 3
          > F(1, 10))
    check(lam**3 < 32000**2)
    check(32000 * gaussian_tail(F(lam, 48), 3) < F(1, 10))
    check(32000 * (60**3 * neg_exp(F(lam, 35)) + 2 * 114**3 * neg_exp(F(lam, 10)))
          < F(1, 100))
    badcoef = 2500 * (81 * 60**3 + F(24, 25) * 114**5)
    check(badcoef**2 * F(2, n) < F(1, 100)**2)
    # Bound exp(-n/250000) by 10! (250000/n)^10 and use lambda <= 2n.
    check((2 * n)**2 * (4 * n)**3 * factorial(10) * F(250000, n)**10
          < F(1, 10**80))
    U = 10000
    check(114 * (U**2 + 228 * U + 2 * 114**2) * neg_exp(F(U, 114))
          < F(1, 10**26))

    # Low energy. Conditional signed clocks and replacement constants.
    n, J, tau = 3 * 10**48, 10**19, F(1, 10**8)
    check(1000 * n**2 < 10**100)
    check(J * tau**2 == lam)
    check(F(J**2, 4 * n) <= F(3, 10**6)**2)
    check(4 * F(11, 720) * F(1, 90) >= F(1, 180)**2)
    check(F(5 * (5 * n - 2 * U), 80 * n) > F("0.3"))
    check(F(n - J, 5 * n + 2 * U) * 5 > F("0.99"))
    check(exp_lower(F(1, 7)) > max(F(19, 22), F(1, 1) / F("1.2")))
    check(F("0.99") / 35 > F(1, 36))
    check(16 * n * factorial(6) / (2 * n * tau**2)**6 < F(1, 10**100))
    c = neg_exp(1)
    check(3 * c / exp_lower((U * tau)**2) < F("1.1")**2)
    check(1 / exp_lower(3 * U**2 * F(3, 10**6)**2) < F("1.01"))
    check(F("1.01")**2 * (1 + F("1.1")**2) < F("1.52")**2)
    check(F("1.52")**2 * F("1.2") / 12 < F("0.5")**2)
    check(72**2 < 2 * 51**2)
    check(6 * c / (8 * exp_lower((U * tau)**2 / 2)) < F("0.3"))
    check(F("0.3") * F("1.01") * F("1.2") < F("0.4"))
    check(F(J, n) <= F(2, 10**15)**2)
    err = (F(1, 10**25) + 3 * 51**4 * F(2, 10**15)
           + F("9.6") * 36**5 * tau**2 + F(U**3, 10**100) + F(U**5, 120 * n**2))
    check(err < F(3, 10**7))
    check(F(U, 36) - F(200, 3) >= 200)
    check(2 * neg_exp(200) * U**3 / 3 < F(1, 10**50))
    check(gaussian_tail(F(1, 10**6), U) < F(1, 10**30))

    # The two uniform caps. Bound the coefficient of a^2 for a <= B.
    check(1 - 2 * F("0.6") + F("0.6")**2 / 2 <= 0)
    check(F(4, 3) + 2 * tau < 2 * F("0.667"))

    # Radial estimate with many uniform terms.
    low = sum(F((-1)**k * 2**(3 + 2 * k), 2**k * factorial(k))
              * (F(1, 3 + 2 * k) - F(4, 8 * (5 + 2 * k))) for k in range(6))
    check(low == F(468068, 675675) and low > F("0.69"))
    w, v = F(4, 3), F("0.025")
    z = w + v
    L = root(z)
    H = L + F(1, 10**6)
    check(hi / 4 * (3 * H + 9 / (lo**2 * L)) * neg_exp(lo**2 * (z / 6 + v / 3))
          < F("0.34"))
    check(F("1.46")**3 < lo)
    check(z * H * (2 * hi)**3 * neg_exp(2 * lo**2 * v)
          / (lo**5 * F("1.46") * (4 * w + 4 * lo**2 * v - 3)) < F("0.17"))

    # Averaging over the residual variance.
    check(F((n - J) * (n - J - 1), 24 * n**2) > F("0.0416"))
    check((lam + F(1, 2)) / 12 < 84)
    check(F("0.61") * F("0.0416") > v)
    check(F("0.39")**2 / 4 - F(4, 15**2) > F("0.02"))
    check(F(7, 8)**2 / 4 - F(4, 49) > F("0.1"))
    for prob, width in [(F("0.02"), 253), (F("0.1"), 838)]:
        check((prob * F("0.17"))**2 > width**3 * F(6, 10**7)**2)
    check(F(3, 4)**2 / 4 - F(4, 64) > F("0.078"))
    check(F("0.078") * F(9, 10**6) > F(6, 10**7))
    c = F("0.667")

    def f_lower(t):
        return F("0.16") * exp_lower(c / t) / (t * (root(t) + F(1, 10**6)))

    check(min(f_lower(F("0.05")), f_lower(F(672))) > F(9, 10**6))
    check(min(f_lower(F("0.16")), f_lower(F(8))) > F("0.0064"))
    t = F("0.16")
    check(F(15, 2) * t < 5 * c)
    check(F(15, 4) * t**2 - 5 * c * t + c**2 >= 0)
    t = F("0.04")
    slope_ratio = c / t**2 - F(3, 2) / t
    check(f_lower(t) * slope_ratio > F("0.0004"))
    check(1 - slope_ratio * (t - F("0.0375")) > 0)
    nu = F("0.0416")
    check(F("0.0004") * (nu - F("0.0375") - nu**2 / 2) > F(1, 10**6))
    print("Rational endpoint checks passed")


def sign_audit():
    """Check the signed-clock decomposition and variance for all n <= 5."""
    count = 0
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        for bits in product((-1, 1), repeat=len(edges)):
            a = [[0] * n for _ in range(n)]
            for (i, j), b in zip(edges, bits):
                a[i][j], a[j][i] = b, -b
            d = list(map(sum, a))
            W = len(edges) + sum(x * x for x in d)
            base = [0] * (len(edges) + 1)
            signs = base.copy()
            for p in permutations(range(n)):
                f = sum(a[p[i]][p[j]] == 1 for i, j in edges)
                base[f] += 1
                row = [sum(a[v][u] for u in p[:i]) for i, v in enumerate(p)]
                for e in product((-1, 1), repeat=n):
                    twice = len(edges) + sum(x * y for x, y in zip(e, row))
                    check(twice % 2 == 0)
                    signs[twice // 2] += 1
            check(signs == [x * 2**n for x in base])
            check(3 * sum((2 * k - len(edges))**2 * x for k, x in enumerate(base))
                  == W * factorial(n))
            count += 1
    print(f"Signed-clock law and variance passed for {count} tournaments")


if __name__ == "__main__":
    endpoints()
    sign_audit()
