"""Rational self-checks for the two signs and the double boundary jump."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy


def require(test):
    if not test:
        raise ArithmeticError("mixed-kernel diagnostic failed")


def interpolation():
    old = runpy.run_path(str(Path(__file__).with_name("check_completion.py")))
    gap, check_psd = old["gap"], old["check_psd"]
    grid = [a ** 6 for a in (F(1, 2), F(2, 3), F(1), F(3, 2), F(2))]
    count = 0
    for n, h, sign in product(range(7, 12), (F(1, 2), F(3, 4), F(1), F(4, 3), F(2)), (-1, 1)):
        r = F(n, 6)
        matrix = [[gap(u, v, h ** 6, r) + sign * h ** 3 * gap(u, v, h ** 6, r - 1)
                   for u in grid] for v in grid]
        check_psd(matrix)
        count += 1
    return count


def ch(a):
    return (a + 1 / a) / 2


def sh(a):
    return (a - 1 / a) / 2


def boundary(c, a, h, m, n, l):
    # a,h,m,n,l stand for exp(bd), exp(gd), exp(bm), exp(gm), exp(b tau/2).
    # Independent inputs test the algebra before the angular restrictions.
    p, q, s, t = m * a, m / a, n * h, n / h
    j2 = 1 - c * c
    den = (p - q) ** 2 + 4 * p * q * j2
    ax, ay = (1 + s * p) / (1 + 2 * c * s + s * s), (1 + t * q) / (1 + 2 * c * t + t * t)
    fx, fy = s / p * ax, t / q * ay
    dt = l * l
    # Real part of the interpolation line at the second upper/lower bank.
    def line(sign):
        # Pairs represent x + i j y.
        def mul(x, y):
            return x[0] * y[0] - j2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]

        d = c * (p - q), p - sign * q
        v1 = mul((dt - c * q, -sign * q), (ax + fx * c * p, fx * p))
        v2 = mul((c * p - dt, p), (ay + fy * c * q, fy * sign * q))
        return ((v1[0] + v2[0]) * d[0] + j2 * (v1[1] + v2[1]) * d[1]) / (
            d[0] ** 2 + j2 * d[1] ** 2)

    jump = (line(-1) - line(1)) / 2
    numerator = (p + q - 2 * c * dt) * (ay - ax) + (dt * (p + q) - 2 * c * p * q) * (fx - fy)
    require(jump == -j2 * p * q * numerator / ((p - q) * den))

    P, Q, R, S = ch(a), sh(a), ch(h), sh(h)
    T, C, V = ch(l), ch(m / l), ch(n)
    k, delta = c / P, P * S / sh(a * h)
    W2 = (ch(s) + c) * (ch(t) + c)
    K2 = (T * ch(p / l) - c) * (T * ch(q / l) - c)
    require(K2 == (P * T - c * C) ** 2 + (T * T - c * c) * sh(m / l) ** 2)
    require(W2 == (R + c * V) ** 2 + j2 * sh(n) ** 2)
    change = ((1 / l - k * l / m) * (ay - ax) + (l - k * m / l) * (fx - fy))
    L = W2 * change / (2 * sh(a * h))
    require(L == delta * (R + c * V) / P * (T - k * C)
            + (1 - delta) * (V + c / R) * (k * T - C)
            + delta * (1 - k * k) * sh(n) * sh(m / l))
    # Compare the squared normalized jump directly with L^2/(W^2 K^2).
    # Cancel the common pi and use t^g = 1 for this normalization,
    # replacing t by l^2 in the positive boundary denominators.
    div = (s * p + l * l) * (t * q + l * l)
    normalized = jump ** 2 * p * q / (j2 * ax * ay * div)
    dxdy = div * (1 + s * p) * (1 + t * q) / (4 * s * t * p * q * l * l)
    majorant = j2 / 4 * (sh(a * h) * P / Q / (P * P - c * c)) ** 2 * K2 / dxdy
    require(normalized / majorant == L ** 2 / (W2 * K2))


if __name__ == "__main__":
    pairs = interpolation()
    trials = 0
    for inputs in product((F(1, 10), F(3, 5), F(49, 50)), (F(6, 5), F(2)),
                          (F(3), F(8)), (F(2, 3), F(1), F(3)), (F(1), F(5)),
                          (F(1, 3), F(1), F(4))):
        boundary(*inputs)
        trials += 1
    print(f"{pairs} positive semidefinite kernels, {trials} exact boundary substitutions")
