"""Exact arithmetic spot checks for the geometric recovery in Section 3."""

from fractions import Fraction
from itertools import combinations, product


def require(condition):
    if not condition:
        raise ArithmeticError("geometric recovery failed")


def determinant(rows):
    # Fraction-free elimination, including row exchanges.
    a = [list(row) for row in rows]
    sign = previous = 1
    n = len(a)
    for i in range(n - 1):
        if not a[i][i]:
            j = next((j for j in range(i + 1, n) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                x = a[i][i] * a[j][k] - a[i][k] * a[j][i]
                require(x % previous == 0)
                a[j][k] = x // previous
        previous = a[i][i]
    return sign * a[-1][-1]


def squared(p, q):
    return sum((x - y) ** 2 for x, y in zip(p, q))


def conic(coefficients):
    a, b, c, d, e, f = coefficients
    return ((a, b, d), (b, c, e), (d, e, f))


def check_five():
    p, u, v = (-1, -2), (2, -1), (0, 4)
    a, b = squared(u, p), squared(v, p)
    inner = (a + b - squared(u, v)) // 2
    gram_det = a * b - inner**2
    # Homogeneous matrix scaled by four times the Gram determinant.
    d, e = b * (a - inner), a * (b - inner)
    actual = (b, -inner, a, d, e, a * d + b * e)
    require(gram_det > 0 and determinant(conic(actual)) == 0)
    checked = 0
    for points in combinations(product(range(4), range(3)), 5):
        if any(determinant([(*q, 1) for q in triple]) == 0
               for triple in combinations(points, 3)):
            continue
        rows = []
        for q in points:
            t = squared(q, p)
            x, y = t - squared(q, u), t - squared(q, v)
            row = (x*x, 2*x*y, y*y, 2*x, 2*y, 1)
            require(sum(h*k for h, k in zip(row, actual)) == 4 * gram_det * t)
            rows.append(row)
        direction = [(-1)**j * determinant([r[:j] + r[j+1:] for r in rows])
                     for j in range(6)]
        require(all(sum(h*k for h, k in zip(row, direction)) == 0 for row in rows))
        require(determinant(conic(direction)) != 0)
        checked += 1
    return checked


def check_three():
    checked = 0
    for p, w in combinations(product(range(-2, 3), range(3)), 2):
        if p[0] == w[0]:
            continue
        for ts in combinations(range(-3, 4), 3):
            a = [squared((t, 0), p) for t in ts]
            u = [squared((t, 0), w) - s for t, s in zip(ts, a)]
            slopes = [Fraction(a[i+1] - a[i], u[i+1] - u[i]) for i in (0, 1)]
            leading = (slopes[1] - slopes[0]) / (u[2] - u[0])
            for i, j in combinations(range(3), 2):
                require(leading * (u[i] - u[j])**2 == (ts[i] - ts[j])**2)
            checked += 1
    return checked


if __name__ == "__main__":
    print("Five-contact configurations:", check_five())
    print("Collinear label recoveries:", check_three())
