"""Arithmetic cross-checks for the two rank bounds. Python 3, standard library."""

from itertools import combinations_with_replacement
from math import comb, prod


def krawtchouk(j, s):
    return sum((-1) ** i * comb(s, i) * comb(99 - s, j - i)
               for i in range(j + 1))


def polynomial(s):
    return prod(99 - 2 * s - r for r in (27, 3, -1, -13, -17))


def check_full():
    coefficients = (-427896, -18648, -8424, 2232, 24, 120)
    for s in range(100):
        value = sum(c * krawtchouk(j, s) for j, c in enumerate(coefficients))
        assert value == polynomial(s)
        if s and s % 2 == 0 and -4 * (99 - s) <= 693 - 14 * s <= 3 * (99 - s):
            assert value <= 0
    lower = coefficients[0] + 231 * coefficients[3] + 693 * 30 * coefficients[5]
    assert coefficients[2] + 7 * coefficients[3] == 7200
    assert coefficients[1] - 7 * coefficients[3] == -34272
    assert 7 * 7200 >= 34272
    assert lower == 2582496 and polynomial(0) == 8980070400 < 4096 * lower
    print("full code size at most", polynomial(0) // lower)


def minimum_squares(n, total):
    a, b = divmod(total, n)
    return b * (a + 1) ** 2 + (n - b) * a ** 2


def check_shortened():
    possible = []
    for s in range(36, 61, 4):
        if 5 * s // 2 >= 5 * (84 - s):  # equality excluded by the spectrum
            continue
        low = minimum_squares(14, s) + minimum_squares(84 - s, 5 * s // 2)
        if low <= s * (s - 22) // 2:
            possible.append(s)
    assert possible == list(range(40, 53, 4))

    # Enumerate the even h entries independently of the convexity argument.
    outcomes = []
    for n0 in range(7):
        for h in combinations_with_replacement((0, 2, 4, 6), 31):
            if sum(h) != 52 - 8 * n0:
                continue
            twice_q = sum(i * i for i in h) + 16 * n0 + 368
            if twice_q >= 672:
                outcomes.append((n0, twice_q, h))
    assert outcomes == [(0, 672, (0,) * 22 + (4,) + (6,) * 8)]
    sums = {(0, 0)}
    for value in outcomes[0][2]:
        sums |= {(n + 1, s + value) for n, s in sums}
    assert (16, 32) not in sums
    print("shortened weights", possible, "five-dimensional even profiles", len(outcomes))


if __name__ == "__main__":
    check_full()
    check_shortened()
