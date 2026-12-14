"""Small rational checks for the two-summand proof. No simulation or Lean."""

from fractions import Fraction as F
from itertools import product
from math import factorial


def require(condition):
    if not condition:
        raise ArithmeticError("a two-summand check failed")


def circle_distance(t):
    return abs(t - round(t))


def steps():
    count = 0
    for size in (8, 17, 64):
        B, rho = 16 * size, F(1, 32 * size)
        require(F(2, B) + 2 * rho / (1 - rho) < F(1, 2 * size))
        for a in range(33):
            s = 1 + F(a, 32)
            phases = sorted((s * r / B) % 1 for r in range(1, B + 1))
            require(max(b - a for a, b in zip(phases, phases[1:] + [phases[0] + 1]))
                    <= s / B)
            count += 1
    return count


def phase_cells():
    # Widely different gaps with nonintegral ratios. Exhaust a small
    # coefficient box, including the largest allowed integer at each place.
    size, k = 8, 3
    B = 16 * size
    Q = 2 * size * B * k
    offsets = [F(1, 10**6), F(7, 10**10), F(11, 10**24)]
    require(all(y / x <= F(1, 32 * size) for x, y in zip(offsets, offsets[1:])))
    count = 0
    for s in (F(1), F(5, 4), F(11, 8), F(13, 7), F(2)):
        for row in offsets:
            raw = [s * row / (B * b) for b in offsets]
            rounded = [F(int((v % 1) * Q), Q) for v in raw]
            for digits in product((1, 3, B // 2, B - 1, B), repeat=k):
                frequency = sum(r / (B * b) for r, b in zip(digits, offsets))
                approx = sum(r * v for r, v in zip(digits, rounded))
                require(circle_distance(frequency * s * row - approx) <= F(1, 2 * size))
                count += 1
    return count


def intervals():
    count = 0
    for N in (16, 32, 53):
        h = F(1, N)
        block = (F(0), F(1)) if N == 16 else (F(0), F(1, 2), F(1))
        for z, s in product((F(0), h / 8, 1 - h / 8, F(1)),
                            (F(1), 1 + h / 8, 2 - h / 8, F(2))):
            z0, s0 = (round(v / h) * h for v in (z, s))
            cells = [(z0 + s0 * u) // h for u in block]
            require(len(set(cells)) == len(block))
            for j, u in zip(cells, block):
                require(0 <= j <= 3 * N)
                for sigma in (-1, 1):
                    w = z + s * (u + sigma * h / 1281)
                    require((j - 1) * h < w < (j + 2) * h)
                    count += 1
    return count


def counts():
    for m in range(2, 26):
        a = [F(1, factorial(i)) for i in range(1, m + 1)]
        require(min(x - y for x, y in zip(a, a[1:])) >= F(1, factorial(m)))
    # One explicit, enormous block. Bound natural logarithms from above by
    # bit counts. For reciprocal factorials N <= 16*m**m.
    size, exponent = 1024, 400
    m = 2**exponent
    B = 16 * size
    k = m // (8 * B * exponent)
    Q = 2 * size * B * k
    log_cost = 2 * (8 + exponent * m) + k**2 * Q.bit_length() + m * size.bit_length()
    require(B * log_cost < m * k)
    require(F(80, size) < F(1, 10))


if __name__ == "__main__":
    print("diagonal gap tests", steps())
    print("phase comparisons", phase_cells())
    print("interval inclusions", intervals())
    counts()
    print("factorial gaps and explicit probability budget passed")
