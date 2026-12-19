"""Rational checks for REGULAR-WEIGHTED.md. Run with assertions enabled."""

from fractions import Fraction as F
from functools import cache
from math import comb


@cache
def b(m, i):
    return F(comb(m, i) * 2 ** (m - i), 3**m) if 0 <= i <= m else F(0)


@cache
def cdf(m, i):
    return sum(b(m, t) for t in range(i + 1))


def inc(m, d, j):
    return F(2, 3) * b(m - d - 1, j - d)


def ordinary(m, s, C, L):
    a = cdf(m - 20, s - 21) / inc(m, 20, s - 1)
    for i in range(s):
        assert sum(inc(m, d, i) for d in range(20)) + a * inc(m, 20, i) >= cdf(m, i)
    return C * b(m, s) * L**20 * (1 + (L - 1) * a) / (9 * cdf(m, s))


def phi(r):
    return F((1000, 975, 735, 545, 400, 290, 210)[min(r, 6)], 1000)


def discount(m, d, w):
    return sum(
        phi(r) * comb(w - 1, r) * comb(m - w, d - r) for r in range(d + 1)
    ) / comb(m - 1, d)


def extra(m, s, d, i, w):
    # Only a witness containing x and at most w-1 further failures
    # needs to be retained.
    if w > m - i:
        return F(0)
    return sum(
        inc(m, d, j)
        * cdf(d, d + i - j)
        * F(comb(m - i - w, j - i), comb(m - i - 1, j - i))
        for j in range(s, m)
    )


def check(k):
    s, B = k // 2, k + 1
    L = F(1046 if k == 79 else 1040, 1000)
    X, Y = (
        F(z, 10**7)
        for z in {
            79: (12400, 2686),
            81: (9800, 2295),
            83: (9200, 2200),
            85: (8200, 2160),
        }[k]
    )
    P = 1 / (1 - X)
    Q = 1 + Y / (1 - X)
    C = L**2 * Q**2
    assert P**2 * Q ** (2 * B - 2) < L and 1 < Q <= P
    values = [F(0)] * s + [ordinary(m, s, C, L) for m in range(s, 2 * s + (k == 85))]
    if k < 85:
        m = 2 * s
        values.append(Y)
        for r in range(m + 1):
            assert max(values[: m + 1 - r]) <= Y * phi(r)
            assert sum(values[: m + 1 - r]) <= X * phi(r)
        # Nonzero weights, in order d=0, d=5 and the five d=s-25 terms.
        row = {
            79: (2090, 7561, 223, 884, 1934, 3227, 4020),
            81: (2000, 8600, 200, 600, 1400, 2300, 6300),
            83: (1900, 9900, 100, 400, 900, 1600, 8800),
        }[k]
        a0, a5, *last = (F(z, 1000) for z in row)
        dstar = s - 25
        coeffs = {0: a0, 5: a5, dstar: sum(last)}
        for w in range(1, m + 1):
            q = {d: discount(m, d, w) for d in coeffs}
            for i in range(s):
                total = sum(a * inc(m, d, i) / q[d] for d, a in coeffs.items())
                if i == s - 1:
                    total += a5 * extra(m, s, 5, i, w) / q[5]
                if i >= s - 5:
                    total += last[i - s + 5] * extra(m, s, dstar, i, w) / q[dstar]
                assert total >= cdf(m, i), (k, w, i, float(total / cdf(m, i)))
        factor = 1 + (L - 1) * sum(a * L**d for d, a in coeffs.items())
        final = C * b(m, s) * factor / (9 * cdf(m, s))
        print(k, "last bound", float(final), "target", float(Y))
        assert final < Y
    assert len(values) == k and sum(values) < X and max(values) <= Y
    print(k, "sum", float(sum(values)), "max", float(max(values)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for k in (79, 81, 83, 85):
        check(k)
    print("PASS weighted increments for degrees 79 to 86")
