"""Finite regressions for the signed quartet construction, using the standard library."""

from itertools import product
from math import cos, fsum, isclose, pi, sqrt


def check(actual, expected):
    assert isclose(actual, expected, rel_tol=1e-10, abs_tol=1e-10), (actual, expected)


def verify(n):
    k = (1 + sqrt(8 * n - 7)) / 2
    lam, mu = k - 2, k / n
    group = range(n)
    law = []
    for signs in product((-1, 1), repeat=n // 2):
        z = [2 * sqrt(lam) / n * fsum(s * cos(2 * pi * j * x / n)
             for j, s in enumerate(signs, 1)) for x in group]
        law.append(z)
        f = [mu + a for a in z]
        check(sum(f), k)
        check(sum(a * a for a in f), k)
        conv = [fsum(f[x] * f[t-x] for x in group) for t in group]
        for t in group:
            check(f[t], f[-t])
            check(conv[t], k if not t else 2)
            check(fsum(f[x] * conv[t-x] for x in group), lam * f[t] + 2 * k)

    def covariance(a, b):
        return lam / n * ((a == b) + (a == -b % n) - 2 / n)

    for a, b in product(group, repeat=2):
        check(fsum(z[a] * z[b] for z in law) / len(law), covariance(a, b))

    # The three covariance products include all three pairings, with multiplicity.
    for a, b, c in product(group, repeat=3):
        d = (-a-b-c) % n
        observed = fsum(z[a]*z[b]*z[c]*z[d] for z in law) / len(law)
        paired = (covariance(a, b) * covariance(c, d)
                  + covariance(a, c) * covariance(b, d)
                  + covariance(a, d) * covariance(b, c))
        count = sum((i*a + j*b + r*c + s*d) % n == 0
                    for i, j, r, s in product((-1, 1), repeat=4))
        check(observed - paired, -lam**2 / n**4 * (n * count - 16))
    print(f"n={n}: {len(law)} sign choices, {n**3} ordered quartets")


if __name__ == "__main__":
    for size in (5, 7, 9, 11, 13):
        verify(size)
