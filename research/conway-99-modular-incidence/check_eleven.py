"""Arithmetic for the eleven-class shell identity in ELEVEN.md. Python 3.12+."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def multiply(x, y):
    return [sum(x[j] * y[i - j] for j in range(i + 1)) for i in range(4)]


def modular_rows():
    """Express the coefficient at q^3 using those at 1, q, q^2."""
    delta = [0, 1, -24, 252]
    e4 = [1, 240, 2160, 6720]
    e6 = [1, -504, -16632, -122976]
    out = {}
    for d in (0, 2, 4, 6):
        row = [0, 0, 0, 1]
        for j in reversed(range(int(d != 0), 3)):
            weight = 28 + d - 12 * j
            b = (weight // 2) % 2
            a = (weight - 6 * b) // 4
            assert a >= 0 and 4 * a + 6 * b == weight
            series = [1, 0, 0, 0]
            for form, power in ((delta, j), (e4, a), (e6, b)):
                for _ in range(power):
                    series = multiply(series, form)
            assert series[j] == 1
            row[j] = -sum(x * y for x, y in zip(row, series))
        out[d] = tuple(-x for x in row[:3])
    assert out == {
        0: (15590400, 151740, 192),
        2: (0, -99180, -552),
        4: (0, 50220, 432),
        6: (0, -22140, -312),
    }
    return out


def radial(d, j, i):
    """Coefficient after applying the Laplacian i times to r^(2j) H_(d-2j)."""
    h = d - 2 * j
    return prod(2 * k * (56 + 2 * h + 2 * k - 2) for k in range(j - i + 1, j + 1))


def transfer(d, rows, n):
    if n == 6:
        return [-1]
    result = []
    for j in range(d // 2 + 1):
        rhs = rows[d - 2 * j][n // 2] * 6**j
        rhs -= sum(c * radial(d, j, i) * n ** (j - i) for i, c in enumerate(result))
        result.append(Fraction(rhs, radial(d, j, j)))
    return result


def lap(poly):
    ans = Counter()
    for (a, b), v in poly.items():
        if a >= 2:
            ans[a - 2, b] += 2 * a * (a - 1) * v
        if b >= 2:
            ans[a, b - 2] += 22 * b * (b - 1) * v
    return ans


def weights(rows, n):
    poly = Counter()
    for d, c in ((6, 1), (4, -10), (2, 9)):
        term = {(2, d - 2): c}
        for coeff in transfer(d, rows, n):
            for k, x in term.items():
                poly[k] += coeff * x
            term = lap(term)
    return poly


def table():
    rows = modular_rows()
    out = {}
    for n in (0, 2, 4, 6):
        poly = weights(rows, n)
        # 11 p^2 + s^2 <= 132.
        for p, s in product(range(-3, 4), range(-11, 12)):
            if (s - p) % 2 or 11 * p * p + s * s > 22 * n:
                continue
            a = (s + 5) % 11 - 5
            if a < 0:
                continue
            t, rem = divmod(7 * (22 * n - 11 * p * p - s * s) + 18 * a * a, 22)
            assert rem == 0 and (t - a) % 2 == 0
            if t < 9 * a or (a == 0 and 0 < t < 12) or (a, t) == (1, 11):
                continue
            value = sum(v * p**u * s**w for (u, w), v in poly.items())
            if n == 6:
                assert value == -p * p * (s * s - 1) * (s * s - 9)
            if value:
                out.setdefault((a, t), Counter())[n] += (2 if a else 1) * value
    return {k: tuple(x[n] for n in (0, 2, 4, 6)) for k, x in out.items()}


def main():
    assert table() == {
        (0, 0): (4216320, -1562112, 0, -53760),
        (0, 14): (0, 115632, -28080, 0),
        (3, 29): (0, 0, 4608, 0),
        (4, 36): (0, 0, 17040, -9360),
        (1, 25): (0, 0, -1536, 0),
        (2, 30): (0, 0, -4848, 240),
        (0, 28): (0, 0, 1608, -72),
        (5, 51): (0, 0, 0, -1536),
    }
    coeff = {k: Fraction(sum(v), 1536) for k, v in table().items()}
    assert coeff == {
        (0, 0): 1693, (0, 14): 57, (3, 29): 3, (4, 36): 5,
        (1, 25): -1, (2, 30): -3, (0, 28): 1, (5, 51): -1,
    }
    assert 1693 - 3 * 99 == 1396 and 57 - 3 * 7 == 36
    assert 3 * 465 < 1396 <= 3 * 466
    for a, t, i, u, target in [
        (1, 25, -2, 1, (3, 29, 2)),
        (5, 51, 3, -1, (3, 29, -1)),
        (2, 30, 3, -1, (0, 14, -1)),
        (2, 30, 4, -1, (0, 0, 0)),
        (2, 30, -2, 1, (4, 36, 2)),
    ]:
        assert (a + 2 * u, t + 30 + 2 * u * (7 * i + a), i + 4 * u) == target
    print("Verified the modular coefficients, eight shell rows and five translations.")


if __name__ == "__main__":
    main()
