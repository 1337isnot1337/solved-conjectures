"""Exact finite examples for sparse-remainders.md, using Python 3.12."""
from fractions import Fraction as F


def test(q, n):
    assert q**2 >= 2 and q**3 * (q - 1) <= 2
    R = 1 / (q - 1)
    c = 1 / (q + q**-2)
    B = q**-1 / (1 - q**-4)
    eta = (R - B - 1) / 2
    assert eta > 0 and c * q < F(4, 5)

    # Generate by single digit updates, recording complete blocks.
    digits = []
    r, slope = q - 1, F(1)
    while len(digits) < n:
        block = [0] if abs(r) <= c else [1 if r > 0 else -1, 0, 0, 0]
        for digit in block:
            slope = q * slope + r
            r = q * r - digit
            digits.append(digit)
            assert abs(r) <= q * c
            assert slope >= q**(len(digits) - 1) / 4
    assert len(digits) == n
    assert 0 < abs(r) < min(eta / 2, F(1, 50))
    assert 0 in digits and 1 in digits and -1 in digits
    positions = [i for i, d in enumerate(digits) if d]
    assert all(b - a >= 4 for a, b in zip(positions, positions[1:]))

    # Compute a whole interval of admissible starting means backwards.
    width = R - eta
    for digit in reversed(digits):
        if not digit:
            assert width >= 1  # the two preimage intervals overlap
            width += 1
        width /= q
    assert width >= R - eta - B > 1 > q**2 / (q + 1)

    # Build both binary words and evaluate them independently at three
    # starting points. Only their mean is used to choose a free digit.
    for y in [-width / q**2, F(0), width / q**2]:
        x = (R + y) / 2
        left = q**2 * x - q
        right = q**2 * x - 1
        for digit in digits:
            if digit:
                a, b = int(digit < 0), int(digit > 0)
            else:
                a = b = int(left + right > R)
            left, right = q * left - a, q * right - b
            assert 0 <= left <= R and 0 <= right <= R
        assert right - left == r
        assert eta / 4 <= min(left, right) <= max(left, right) <= R - eta / 4
    print(q, n, len(positions), "nonzero digits, 0 < absolute error < 1/50")


if __name__ == "__main__":
    for base, depth in [(F(10, 7), 227), (F(13, 9), 267), (F(3, 2), 254),
                        (F(23, 15), 123), (F(77, 50), 75)]:
        test(base, depth)
