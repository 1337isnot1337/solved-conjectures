"""Exact supporting computations for conjugates.md. Run with Python 3."""

from fractions import Fraction as F


# Coefficients starting at degree zero.
f = [1] * 8 + [0, -1, -1, -1, 1]


def remainder(a, b):
    """Remainder modulo b over the field with five elements."""
    a = [x % 5 for x in a]
    while len(a) >= len(b):
        k = a[-1] * pow(b[-1], -1, 5) % 5
        for i in range(1, len(b) + 1):
            a[-i] = (a[-i] - k * b[-i]) % 5
        while a and not a[-1]:
            a.pop()
    return a


def check_example():
    # Reduction of x^(5^j) by iterating the fifth-power map in characteristic 5.
    x = [0, 1]
    u = x[:]
    for j in range(1, 13):
        expanded = [0] * (5 * (len(u) - 1) + 1)
        expanded[::5] = u
        u = remainder(expanded, f)
        if j in (4, 6):
            a, b = f, u[:] + [0, 0]
            b[1] -= 1
            b = remainder(b, f)
            while b:
                a, b = b, remainder(a, b)
            assert len(a) == 1
    assert u == x
    grid = [F(t, 100) for t in (142, 143, 163, 164)]
    for t, sign in zip(grid, (1, -1, -1, 1)):
        assert sign * sum(c * t**i for i, c in enumerate(f)) > 0
    print("degree 12, irreducible mod 5, signs + - - +")


def check_paths(q, j):
    R = 1 / (q - 1)
    w = (1 + (R - 1) * j / 100) / q
    assert 1 < q * w < R

    def high(t):
        return int(q * t > 1)

    def low(t):
        return int(q * t >= R)

    for alternating in (False, True):
        u, v = q * w - 1, q * w
        total = 0
        for n in range(64):
            assert 0 < u < R and 0 < v < R
            if not alternating:
                a, b = high(u), low(v)
                total += v - u
                assert total >= 1
            else:
                a, b = (high(u), low(v)) if n % 2 else (low(u), high(v))
                total += (-1) ** n * (b - a)
                assert total >= 0
            u, v = q * u - a, q * v - b


if __name__ == "__main__":
    check_example()
    for base in (F(6, 5), F(10, 7), F(3, 2), F(8, 5), F(809, 500)):
        for i in range(1, 100):
            check_paths(base, i)
        print(f"{base}: 99 starts, both policies, 64 steps")
