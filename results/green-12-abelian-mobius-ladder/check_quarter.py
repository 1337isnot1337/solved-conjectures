"""Rational polynomial certificates and finite ladder checks. Standard library."""

from fractions import Fraction as F
from itertools import combinations, product


X0 = F(141, 5000)


def require(condition, message):
    if not condition:
        raise ArithmeticError(str(message))


def coefficients(function, degree, a, c, d):
    """Newton interpolation of (d+dt)^degree function((a+ct)/(d+dt))."""
    def evaluate(t):
        denom = d * (1 + t)
        return denom**degree * function(F(a + c * t, denom))

    values = [evaluate(t) for t in range(degree + 1)]
    coeff = [F(0)] * (degree + 1)
    basis = [F(1)]
    for j in range(degree + 1):
        for i, b in enumerate(basis):
            coeff[i] += values[0] * b
        values = [v - u for u, v in zip(values, values[1:])]
        basis = [(u - j * v) / (j + 1)
                 for u, v in zip([F(0)] + basis, basis + [F(0)])]
    for t in (1, degree + 1, degree + 3):
        require(sum(e * t**i for i, e in enumerate(coeff)) == evaluate(t), "interpolation")
    require(min(coeff) > 0, coeff)
    return min(coeff)


def small(s, x):
    b = F(109, 20)
    return ((5 + 10 * x - 2 * b**4 * s**2 * (x - s**4)) * (b - 3 - s)**4
            - b**4 * s * (1 - s)**5)


def fifth(y):
    return 25 * y**5 / 27 + y**6 / 36 - 4 * y**4 / 27 + y**2 * (3 * y - 2)**2 / 18


def seventh(t):
    y = 1 + t**4
    u = 1 + 3 * t
    big_b = sum(i * y**(i - 1) * u**(5 - i) for i in range(1, 6))
    a = 35 * y**3 / 8
    b = 7 * y**5 / 2 - 16 * big_b / 243
    c = y**7 - 1 - 16 * y**6 / 243
    return 4 * a * c - b**2


def scalar_checks():
    for x in (F(0), X0):
        for a, c in ((0, 3), (3, 10)):
            low = coefficients(lambda s: small(s, x), 10, a, c, 10)
            print("fifth, x =", x, "interval", a, c, "minimum", low)
    require(fifth(1 + X0) > 1, "cutoff")
    require(X0 > F(2, 5)**4, "seventh domain")
    print("fifth cutoff surplus", fifth(1 + X0) - 1)
    print("seventh minimum", coefficients(seventh, 40, 2, 5, 5))


def matmul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def trace_product(a, b):
    return sum(x * y for ra, cb in zip(a, zip(*b)) for x, y in zip(ra, cb))


def host(matrix):
    """Nonnegative integer entries with uniform row and column means."""
    n, m = len(matrix), len(matrix[0])
    total = sum(map(sum, matrix))
    area = m * n
    require(all(sum(row) * n == total for row in matrix), "rows")
    require(all(sum(col) * m == total for col in zip(*matrix)), "columns")
    require(0 < total and max(map(max, matrix)) * area <= 4 * total, "contrast")
    rungs = [(a, b) for a in range(n) for b in range(m) if matrix[a][b]]
    # Matrix relative to counting measure, including the incoming rung weight.
    mat = [[matrix[a][d] * matrix[c][b] * matrix[c][d] for c, d in rungs]
           for a, b in rungs]
    scale = F(area**2, total**3)
    y = scale * F(sum(matrix[a][b] * sum(row) for (a, b), row in zip(rungs, mat)), total)
    t2 = matmul(mat, mat)
    t3 = matmul(t2, mat)
    t4 = matmul(t2, t2)
    five = scale**5 * trace_product(t2, t3)
    seven = scale**7 * trace_product(t3, t4)
    require(y >= 1 and five >= fifth(y), "local-degree estimate")
    require(five >= 1 and seven >= 1, "density bound")
    if y <= 1 + X0:
        require(five >= y**5 - 5 * (y - 1) - 10 * (y - 1)**2, "small moment")
    return len(set(map(sum, mat))) > 1


def examples():
    count = varying = 0
    for n, m in product(range(1, 5), repeat=2):
        for degree in range(1, m + 1):
            if degree * n % m:
                continue
            rows = [tuple(int(i in chosen) for i in range(m))
                    for chosen in combinations(range(m), degree)]
            for matrix in product(rows, repeat=n):
                if all(sum(col) * m == n * degree for col in zip(*matrix)):
                    varying += host(matrix)
                    count += 1
    for seq in ((4, 2, 1), (1, 1, 1, 1, 0, 0), (4, 1, 0, 3),
                (1, 3, 4, 5, 1), (5, 2, 1, 4, 3), (1, 8, 3, 2)):
        matrix = [seq[i:] + seq[:i] for i in range(len(seq))]
        varying += host(matrix)
        count += 1
    print("finite hosts", count, "with varying local degrees", varying)
    require(varying > 0, "nonconstant degree examples")


if __name__ == "__main__":
    scalar_checks()
    examples()
