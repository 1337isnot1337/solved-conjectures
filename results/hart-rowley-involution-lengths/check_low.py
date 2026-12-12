"""Rational checks for the low-frequency integral for each moment envelope."""

import sys
from fractions import Fraction as F
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Assertions are required")

r = 78
P = 10**24
pi = F(314159, 100000)


def upper(B, j, N=4096):
    # u = 4 z, right endpoint for the increasing factors z and powers of z,
    # left endpoint for the Gaussian. Work in units of 1/P.
    sums = 0
    for k in range(1, N + 1):
        x = y = 0
        for i in range(r - 1, 2, -2):
            # x holds odd powers, y holds even powers. At the end
            # the two results omit z^3 and z^4 respectively.
            x = (x * k * k + N * N - 1) // (N * N) + B[i]
            y = (y * k * k + N * N - 1) // (N * N) + (B[i + 1] if i + 1 < r else 0)
        y = (y * k + N - 1) // N
        length = isqrt(x * x + y * y) + 1
        # Lower rounding for exp(8*z_left^2) via positive Taylor terms
        E = P
        for i in range(32, 0, -1):
            E = P + (E * 8 * (k - 1) ** 2) // (i * N * N)
        sums += (length * P * k ** (3 + j) + E - 1) // E
    main = F(sums, P * N ** (4 + j))
    # Tail of the Taylor polynomial for the true characteristic
    # function and tails of all the truncated Gaussian polynomials.
    remainder = F()
    for i in range(r + 1):
        h = (r - i + 1) // 2
        count = int(i < r) + int(i % 2 == 0)
        remainder += F(count * B[i] * 8**h, P * factorial(h) * (i + 2 * h + j + 1))
    return (main + remainder) * 4 ** (j + 1) / pi


def main(file):
    table = {}
    with open(file) as f:
        for p, i, z in (map(int, line.split()) for line in f):
            assert 8 <= p <= 48 and 3 <= i <= r and z >= 0
            assert (p, i) not in table
            table[p, i] = z
    assert len(table) == 41 * (r - 2)
    for j, p0, target in [(1, 14, F(46, 1000)), (2, 15, F(102, 1000))]:
        B = [P, 0, 0] + [
            max(table[p, i] for p in range(p0, 49)) for i in range(3, r + 1)
        ]
        result = upper(B, j)
        print(
            "j =",
            j,
            "p >=",
            p0,
            "bound below",
            F((result * 10**7).__ceil__(), 10**7),
            flush=True,
        )
        assert result < target


if __name__ == "__main__":
    main(sys.argv[1])
