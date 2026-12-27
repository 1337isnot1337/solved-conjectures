"""Finite cross-checks for DIAGONAL.md. Standard library only.

The incidence-algebra comparison uses integers. The last diagnostic uses
floating point and checks no assertion about the limiting root count.
"""

from fractions import Fraction
from math import atan, atan2, comb, cos, log, pi, sqrt

from verify_mixed import from_poset


def horner(coefficients, at):
    value = 0
    for coefficient in reversed(coefficients):
        value = at * value + coefficient
    return value


def moment(n, t):
    """Average of (1-t + 2i sqrt(t) cos(phi))^n."""
    return sum(
        comb(n, 2 * j) * comb(2 * j, j) * (-t) ** j * (1 - t) ** (n - 2 * j)
        for j in range(n // 2 + 1)
    )


def check_moments(size):
    rows = from_poset(size)
    for t in range(size + 1):
        # f[j] is (u^(j+1)-v^(j+1))/(u-v). Avoid any division by v-w.
        f = [1, 1]
        for j in range(2, size):
            f.append(f[-1] + t * f[-2])
        d = [moment(j, t) for j in range(size + 1)]
        previous = 1
        for n in range(1, size + 1):
            c = d[n] + t * sum(f[j - 1] * d[n - j] for j in range(1, n + 1))
            e2 = c - (1 + t) * previous + t * f[n - 1]
            diagonal = horner(rows[n, n], -t)
            neighbor = horner(rows[n, n - 1] if n > 1 else rows[(1,)], -t)
            assert c == diagonal
            assert e2 == 2 * (diagonal - neighbor)
            # Also check the recurrence used for the numerical diagnostic
            # against these exact values, with rational division throughout.
            c_ratio, e_ratio = normalized(n, Fraction(t))
            assert c_ratio * (1 + t) ** n == c
            assert 2 * e_ratio * (1 + t) ** n == e2
            previous = c
    print(f"Exact checks passed for 1 <= n <= {size}, t = 0,...,{size}.")


def normalized(n, t):
    """Normalized recurrence for (C_n/R^n, E_n/R^n) from equation (37)."""
    R = 1 + t
    x = (1 - t) / R
    d0, d = 0, 1  # Legendre values
    h0, h = 0, 0  # correction to the Legendre term
    f0, f = 0, 1 / R
    for j in range(1, n + 1):
        d0, d = d, ((2 * j - 1) * x * d - (j - 1) * d0) / j
        h0, h = h, (h + t * d0) / R + t * h0 / R**2
        if j < n:
            f0, f = f, f / R + t * f0 / R**2
    return d + h, (d + h - d0 - h0 + t * f) / 2


def residuals(n, t):
    """Absolute residual divided by the oscillation amplitude."""
    r, R = sqrt(t), 1 + t
    theta, y = 2 * atan(r), 2 * r / R
    u = (1 + sqrt(1 + 4 * t)) / 2
    v = 1 - u
    D = sqrt((u - 1 + t) ** 2 + 4 * t)
    W = complex(1 - t, 2 * r)
    ac = t * u / ((u - v) * D)
    ae = t / (2 * (u - v)) * (1 - (u - 1) ** 2 / D)
    fc = (W - 1) * (W + t) / ((W - u) * (W - v))
    fe = fc * (W - R) / (2 * W)
    c, e = normalized(n, t)
    for value, a, factor in [(c, ac, fc), (e, ae, fe)]:
        amplitude = sqrt(2 / (pi * n * y)) * abs(factor)
        phase = (n + 0.5) * theta - pi / 4 + atan2(factor.imag, factor.real)
        yield abs((value - a * (u / R) ** n) / amplitude - cos(phase))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_moments(12)
    for n in (256, 1024, 4096, 16384):
        T = sqrt(log(n) / n)
        points = [0.125 * T, 0.25 * T, T / sqrt(8), 0.5 * T, T, 1, 2, 3, 1 / T, 4 / T]
        worst = max(err for t in points for err in residuals(n, t))
        print(f"n={n:5d}, max sampled normalized error (floating point): {worst:.4g}")
