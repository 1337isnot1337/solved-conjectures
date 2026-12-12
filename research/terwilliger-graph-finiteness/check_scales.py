"""Exact comparisons in FOUR.md. Python 3 standard library only."""

from fractions import Fraction as Q
from math import comb


def projection(s, r, a, c):
    """Coefficients (5) and (6) in SCALES.md."""
    assert s in (3, 4)
    b = [Q(0)]
    for _ in range(s):
        b.append(1 + b[-1] / r)
    p = a - c
    e = Q(-a, r)
    out = []
    for i in range(1, s + 1):
        m = s - i
        if i == 1:
            den = r + 1 - c + p * e - e * e
            assert den > 0
            z = c * (r * b[s] - e * b[s - 1]) ** 2 / (r * den)
            z += -b[s] ** 2 + a * b[s - 1] ** 2 / r
        elif 2 * i == s:
            z = (c - 1) * b[m + 1] ** 2 + a * b[m] ** 2 / r
            z -= c * (2 * b[m] + p * b[m + 1]) ** 2 / (4 * r + p * p)
        else:
            z = -b[m + 1] ** 2 + p * b[m] ** 2 / r
        out.append(z)
    return out


def comparison(coeffs, r):
    """No positive entry follows a negative one. Return (3) in SCALES.md."""
    negative = False
    for v in coeffs:
        assert not (negative and v > 0)
        negative |= v < 0
    return coeffs[0] * Q(r * r, r * r - 1) + sum(coeffs[1:])


def four(r, a, c):
    """Clear denominators for the larger loop. Return numerator, denominator."""
    scale = r**3
    b2 = scale + r * r
    b3 = b2 + r
    b4 = b3 + 1
    p = a - c
    den1 = r * r * (r + 1 - c) - p * a * r - a * a
    den2 = 4 * r + p * p
    assert r > a > c and den1 > 0
    # First numerator is r * scale^2 * den1 * K_1.
    first = c * (r * r * b4 + a * b3) ** 2 + den1 * (a * b3**2 - r * b4**2)
    assert first > 0
    # Second numerator is r * scale^2 * den2 * (K_2 + K_3 + K_4).
    tail = (r * (c - 1) * b3**2 + (a - r) * b2**2 + (p - r) * scale**2) * den2
    tail -= c * r * (2 * b2 + p * b3) ** 2
    num = r * r * first * den2 + (r * r - 1) * tail * den1
    den = r * scale**2 * (r * r - 1) * den1 * den2
    return num, den


def odd(s, r, a):
    """Odd calculation with M and N as in (5) of ODD.md."""
    assert s >= 5 and s % 2 == 1 and r > a >= 4
    q = s // 2
    p = a - 2
    # Evaluate M and N at u=1 first to choose u=r/(r+X).
    mx = Q((2 * a - 1) ** 2, 2) - Q((a - 1) * (7 * a + 5), 8)
    nx = Q(a * (a - 1), 4)
    assert mx + nx == Q(11 * a * a - 16 * a + 9, 8)
    u = r / (r + mx + nx)
    h = u**2 * (a - 1) / 4
    mcoef = (u**2 * Q((2 * a - 1) ** 2, 2) - 4 * h - 2 * h * u * (2 * a - 1)
             + 2 * h**2 - p * (1 - u)**2 + 2 * u * (1 - u))
    ncoef = u**2 * nx
    b = [Q(0)]
    for _ in range(s):
        b.append(1 + b[-1] / r)
    out = []
    for i in range(1, s + 1):
        m = s - i
        if i <= q:
            z = b[m + 1] ** 2 + a * b[m] ** 2 / r - Q(2, r ** (2 * m))
            if i == 1:
                z += 2 * (1 + Q(a * a, r)) * b[m] ** 2 / r
            if i == q:
                z -= ncoef * b[m] ** 2 / r
        elif i == q + 1:
            z = -((1 - u) * b[q] + Q(1, r**q)) ** 2 - mcoef * b[q] ** 2 / r
        else:
            z = -b[m + 1] ** 2 + p * b[m] ** 2 / r
        out.append(z)
    return out


def determinant(r, a, x):
    """Extra test at scale three, from FOUR.md."""
    b2 = Q(r + 1, r)
    b3 = 1 + b2 / r
    e = Q(-a, r)
    c0 = -3 * (a - 2)
    a0 = (1 - Q(1, r * r)) * (r - c0) / b2**2 + Q(1, 10)
    b0 = 4 - 3 * a
    k = r + 1

    def h(t):
        return k - 1 / b2 - t - (r - 1 + (a - 2) * t - t**2)

    def cross(t):
        return (k - t) * (2 + h(t) / (r - a))

    y = k - 1 / b2 - x
    m11 = 4 * y - 2 * (y - h(x)) + h(x) ** 2 / (r - a) + a - r * (b3 / b2) ** 2
    m12 = cross(x) - cross(a) - 2 * a
    m22 = (k - x) ** 2 / (r - a) + a - r * b2**2 - c0
    return (m11 - a0 - b0 * (x - e)) * m22 - m12**2


def bernstein_positive(r, a):
    """Interpolate on each interval by Newton differences, then use Bernstein."""
    degree = 6
    for i in range(-8 * a, 8 * a):
        # x = (i + t)/8 for 0 <= t <= 1. Evaluate at t=j/degree.
        values = [determinant(r, a, Q(i * degree + j, 8 * degree))
                  for j in range(degree + 1)]
        power = [Q(0)] * (degree + 1)
        basis = [Q(1)]
        for j in range(degree + 1):
            # basis represents binomial(degree*t, j)
            for l, z in enumerate(basis):
                power[l] += values[0] * z
            values = [y - x for x, y in zip(values, values[1:])]
            basis = [(degree * y - j * x) / (j + 1)
                     for x, y in zip(basis + [Q(0)], [Q(0)] + basis)]
        for j in range(degree + 1):
            value = sum(power[l] * comb(j, l) / comb(degree, l) for l in range(j + 1))
            assert value > 0, (r, a, i, j, value)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that the assertions are active.")
    extra = []
    count = 0
    for r in range(5, 19):
        for a in range(4, r):
            count += 1
            if comparison(projection(3, r, a, 2), r) <= 0:
                bernstein_positive(r, a)
                extra.append((r, a))
    print("Scale three:", count, "pairs. Additional determinant tests (r, a):", extra)
    for c, last in ((2, 42), (3, 769)):
        count = 0
        for r in range(5, last + 1):
            for a in range(4, r):
                num, den = four(r, a, c)
                assert num > 0, (r, a, c)
                if r <= 32 or a in (4, r // 2, r - 1):
                    assert Q(num, den) == comparison(projection(4, r, a, c), r)
                count += 1
        print(f"Scale four, c={c}: {count} pairs through degree {last + 1}.")
    for s in range(5, 19, 2):
        count = 0
        for r in range(5, 3 * s**2 // 2 + 1):
            for a in range(4, r):
                # Skip only pairs covered by the analytic criterion (1).
                if 8 * ((s - 2) * (a - 1) + 3) >= 11 * a * a - 16 * a + 9:
                    continue
                y = 2 * a * a - 2 * a + 1
                if ((s - 2) * (a - 1) + 3) * (r + y) >= r * y:
                    continue
                assert comparison(odd(s, r, a), r) > 0, (s, r, a)
                count += 1
        print(f"Scale {s}: {count} additional comparisons through degree {3 * s**2 // 2 + 1}.")


if __name__ == "__main__":
    main()
