"""Exact diagnostics for the mixed derivative. Python standard library only."""

from fractions import Fraction as F
from math import isqrt


def power(x, m):
    """Positive power on the chosen grid of perfect sixth powers."""
    if m.denominator == 1:
        return x ** m.numerator
    root = next(k for k in range(1, 65) if k ** m.denominator == x.numerator)
    base = next(k for k in range(1, 65) if k ** m.denominator == x.denominator)
    return F(root, base) ** m.numerator


def value(x, m):
    return m if x == 1 else (power(x, m) - 1) / (x - 1)


def interpolate(u, v, x, m, f):
    if u != v:
        slope = (value(u, f) - value(v, f)) / (power(u, m) - power(v, m))
    else:
        deriv = (f * (f - 1) / 2 if u == 1 else
                 (f * power(u, f) / u - value(u, f)) / (u - 1))
        slope = deriv * u / (m * power(u, m))
    return value(u, f) + slope * (power(x, m) - power(u, m))


def gap(u, v, x, m):
    return interpolate(u, v, x, m, m) - value(x, m)


def check_psd(matrix):
    """Symmetric elimination, including singular pivots."""
    size = len(matrix)
    for i in range(size):
        for j in range(size):
            if matrix[i][j] != matrix[j][i]:
                raise ArithmeticError("asymmetry")
        pivot = matrix[i][i]
        if pivot < 0 or (not pivot and any(matrix[i][i:])):
            raise ArithmeticError("negative direction")
        if pivot:
            for j in range(i + 1, size):
                for k in range(i + 1, size):
                    matrix[j][k] -= matrix[j][i] * matrix[i][k] / pivot


def check(r, x, points):
    root = F(isqrt(x.numerator), isqrt(x.denominator))
    if root ** 2 != x:
        raise ValueError("non-square")
    kernels = [[], [], []]
    for u in points:
        rows = [[], [], []]
        for v in points:
            diagonal = gap(u, v, x, r)
            mixed = gap(u, v, x, r - 1)
            if mixed != interpolate(u, v, x, r - 1, r) - value(x, r):
                raise ArithmeticError("wrong mixed interpolation")
            if diagonal != power(x, r) * gap(1 / u, 1 / v, 1 / x, r):
                raise ArithmeticError("reciprocity")
            rows[0].append(mixed)
            rows[1].append(diagonal - mixed)
            rows[2].append(diagonal - root * mixed)
        for kernel, row in zip(kernels, rows):
            kernel.append(row)
    for kernel in kernels:
        check_psd(kernel)


if __name__ == "__main__":
    points = [a ** 6 for a in (F(1, 2), F(2, 3), F(1), F(3, 2), F(2))]
    exponents = [F(2), F(7, 3), F(5, 2), F(3), F(10, 3), F(4), F(7)]
    tests = points + [F(3, 4) ** 6, F(4, 3) ** 6]
    for r in exponents:
        for x in tests:
            check(r, x, points)
    print(f"{len(exponents) * len(tests)} parameter pairs, "
          f"{3 * len(exponents) * len(tests)} positive semidefinite kernels")
