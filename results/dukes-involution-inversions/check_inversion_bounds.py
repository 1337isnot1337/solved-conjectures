"""Rational enclosures for the Fourier estimates."""

from fractions import Fraction as Q
from math import ceil, floor, isqrt

R = Q(3, 1000)
UNIT = 10**16
GRID = 256


def lower_exp(x):
    """Lower bound for exp(-x) using (1-x/K)**K."""
    if not 0 <= x < 65536:
        raise ValueError(x)
    v = floor((1 - x / 65536) * UNIT)
    for _ in range(16):
        v = (v * v) // UNIT
    return Q(v, UNIT)


def upper_exp(x):
    """Upper bound for exp(-x) using (1+x/K)**(-K)."""
    if x < 0:
        raise ValueError(x)
    v = ceil(UNIT / (1 + x / 65536))
    for _ in range(16):
        v = -((-v * v) // UNIT)
    return Q(v, UNIT)


def estimate(v):
    absolute = main = tail = d2 = dh = h2 = 0
    for i in range(12 * GRID):
        u, t = Q(i, GRID), Q(i + 1, GRID)
        g = max(Q(7, 11), 1 - t * t / (6 * v))
        w = (g * u) ** 2
        upper = upper_exp(w / (2 + 2 * R * w))
        absolute += ceil(UNIT * t**2 * upper)
        if u >= Q(7, 2):
            tail += ceil(UNIT * t**2 * upper)
            continue
        f = 1 - R * t * t / 2
        lower = lower_exp(t**2 / 2 + R * t**4 / (8 * f))
        main += floor(UNIT * w * lower)
        d2 += ceil(UNIT * t**4 * upper / 2)
        dh += ceil(UNIT * t**6 * upper / (6 * f))
        h2 += ceil(UNIT * t**8 * upper / (72 * f**2))
    if Q(absolute, UNIT * GRID) + Q(1, 10000) >= 2:
        raise ArithmeticError("absolute integral")
    ans = [Q(x, UNIT * GRID) for x in (main - tail, d2, dh, h2)]
    ans[0] -= Q(1, 10000)
    print(v, *(float(x) for x in ans))
    return ans


def check_integrals():
    for v, bounds in (
        (32, (115, 226, 400, 230)),
        (500, (121, 195, 316, 170)),
    ):
        a, b, c, d = estimate(v)
        if not (
            100 * a > bounds[0]
            and 100 * b < bounds[1]
            and 100 * c < bounds[2]
            and 100 * d < bounds[3]
        ):
            raise ArithmeticError((v, a, b, c, d))


def root_hi(x):
    return Q(isqrt(floor(x * UNIT**2)) + 1, UNIT)


def central_quadrature():
    # Bound Var(A_T)/S for 0 <= ns <= 8.
    cells = 160
    result = 0
    for k in range(64):
        a, b = Q(k, 8), Q(k + 1, 8)
        numerator = denominator = 0
        for i in range(cells):
            y = Q(i, cells)
            x = y + Q(1, cells) + Q(1, 4096)
            lo, hi = a * y, b * x
            e = 1
            for j in range(18, 0, -1):
                e = 1 + e * (2 * lo) / (j + 1)
            add = root_hi(x**3 / e) * (1 + min(hi / 3, 1)) ** 2
            numerator += ceil(UNIT * add)
            h = Q(1, 3) + 2 * hi**2 / 45
            denominator += floor(UNIT * y**2 * h / (1 + hi**2 * h))
        den = Q(denominator, UNIT * cells) - Q(1, 3 * 4096**2)
        num = Q(1003, 1000) * Q(numerator, UNIT * cells)
        if den <= 0 or num > 64 * den * Q(11, 100):
            raise ArithmeticError((k, float(num / (64 * den))))
        result = max(result, num / (64 * den))
    print("small positive tilt", float(result))


def parity():
    # Test both signs of 3 F_n(z) + or - 50 F_n(-z) by homogeneity.
    # Put z = 1+x. The large interval is split at one and the lower
    # part is reversed by z -> 1/z before applying a Taylor bound.
    prev = curr = [1]
    for n in range(2, 26):
        out = curr + [0] * (n - 1)
        for j in range(n - 1):
            for k, c in enumerate(prev):
                out[2 * j + 1 + k] += c
        prev, curr = curr, out
        if n < 24:
            continue
        for a in (curr, curr[::-1]):
            def translate(values):
                b = []
                for c in reversed(values):
                    b = [c] + b
                    for i in range(len(b) - 1):
                        b[i] += b[i + 1]
                return b

            total = translate(a)
            signed = translate([c * (-1) ** k for k, c in enumerate(a)])
            for sign in (1, -1):
                v = 0
                for x, y in reversed(list(zip(total, signed))):
                    v = (3 * x + sign * 50 * y) + Q(min(v, 0), 40)
                if v <= 0:
                    raise ArithmeticError(n)
    print("parity verified")



def check_rows():
    """The final scalar margins and tail exponents, with rational bounds."""
    rows = [
        (33, 66, Q(1, 3), Q(47, 100), 105, 116),
        (47, 90, Q(44, 100), Q(47, 100), 110, 101),
        (97, 160, Q(83, 100), Q(47, 100), 120, 74),
        (17, 50, Q(1, 3), Q(47, 100), 110, 116),
        (17, 50, Q(79, 100), Q(47, 100), 122, 76),
        (17, 50, Q(97, 100), Q(21, 100), 34, 76),
        (17, 50, Q(99, 100), Q(1, 13), 33, 76),
    ]
    for m, r, j, p, k, h in rows:
        mu, cut, variance, height = (Q(x, 1000) for x in (m, r, k, h))
        alpha = 1 - (cut + Q(1, 4096)) / j
        d = root_hi(variance / p)
        cost = 195 * d**2 + 316 * d * height + 170 * height**2
        if (cost + 5) ** 2 >= 121**2 * alpha**5 or alpha < Q(79, 100):
            raise ArithmeticError((m, r, alpha))
        for x, target in ((cut, 26), (Q(24, 100), 150)):
            t = (x - mu) / (x + mu)
            log_lo = 2 * sum(t**i / i for i in range(1, 14, 2))
            if 2048 * (x * log_lo - x + mu) <= target:
                raise ArithmeticError((m, r, x, target))
    print("central margins", len(rows))


def check_left():
    """Outward bounds for 1/20 <= w <= 40. All lower bounds are positive."""
    n = 4096
    count = 0
    for m, first, last, keep in ((200, 10, 800, False), (20, 80, 800, True)):
        for k in range(first, last):
            lo, hi = Q(k, m), Q(k + 1, m)
            dl = root_hi(1 + 4 * lo) - Q(1, UNIT)
            du = root_hi(1 + 4 * hi)
            c = (1 - 1 / dl) * 2 * lo**2 + (1 + 4 * lo**2) * lo / du**3
            b = 4 * hi**2
            a = root_hi(1 + b)
            g = (42 * hi + 25) / n
            v = (1 - g) * c
            individual = max(b, (1 + 2 * b) * 4 * hi / (1 + 4 * hi))
            if v * n <= 32 or individual > Q(3, 1000) * n * v:
                raise ArithmeticError((k, "variance"))
            if a**2 >= n * v:
                raise ArithmeticError((k, "shift"))
            if keep:
                t = g / lo + Q(23, 10000)
                f = (root_hi(g * t) + t) / 2
                u = (a + 1) ** 2 * f / 2 + a**2 / n
                ratio = 1 + (Q(5, n) + g * b / (2 * c)) / (1 - g)
            else:
                u = (1 + 2 * b) * g * min(hi, Q(1, 2)) + (b + a**2) / n
                ratio = 1 + Q(5, n) / (1 - g)
            delta = root_hi(u / v) + Q(1, 1000)
            height = 6 * a * root_hi(1 / (n * v))
            cost = 226 * delta**2 + 400 * delta * height + 230 * height**2
            if ratio**3 * cost**2 >= 110**2:
                raise ArithmeticError((k, "cost"))
            count += 1
    print("left intervals", count)


if __name__ == "__main__":
    check_integrals()
    central_quadrature()
    parity()
    check_rows()
    check_left()
