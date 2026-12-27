#!/usr/bin/env python3
"""Finite arithmetic checks for the order-six argument (Python 3.10+).

Test the endpoint rules at d₀ = 10, the upper guard carry inequalities,
the middle digit margins and the reset schedule. Small power-of-two
radices allow exhaustive tests of mixing coefficients in a dyadic box.
These checks do not construct the cyclic groups, validator or basis.
"""

from itertools import combinations_with_replacement, product


def check_middle():
    # A sample u for the digit inequalities alone.
    u, carry = 10, 1000
    radix = 1 << (34 * u)
    display = radix // 6000
    assert 2 * carry < display
    assert 5 * display + 2 * carry < radix
    assert 10 * display + carry < radix // 2
    assert 4 * 10000 * (1 << u) ** 4 < radix // 10
    assert carry + 10 * 5 * radix + radix // 2 < carry * radix

    # Tops, the integer equality without wrap, and overlap with the tail.
    T = 10**10
    U = T // 5 + 100
    assert 6 * 602 + 4 * (U + 11) < T - 1
    assert T + 303 + 4 * (U + 11) < 2 * T - 1
    assert 300 < T - 1 - 4 * (U + 11)
    assert 5 * 20 <= T - 1 - 4 * U and T - 1 <= 5 * U
    assert 6 * 20 <= 299 and T + 300 <= 6 * U
    assert 5 * (U + 11) < T + 1200
    assert 1201 * 15 < T and 15 * (T - 1 - 4 * (U + 11)) > T

    # A singleton (None) is nonfree everywhere. All five- and six-slot
    # rows use the same cycles on the first 30 positions of each block.
    slots = [None] + [(n, i) for n in (5, 6) for i in range(n)]
    count = 0
    for labels in combinations_with_replacement(slots, 4):
        resets = [j for j in range(30) if all(
            p is None or j % p[0] != p[1] for p in labels
        )]
        assert resets
        assert max(b - a - 1 for a, b in zip(resets, resets[1:] + [31 + resets[0]])) < 62
        count += 1
    print(count, "four-label reset patterns, middle arithmetic margins passed")


# Upper radix and height parameters. The profile tests use d₀ = 10
# only to evaluate endpoints, without trying to fit all selector tables.
B, D0 = 1 << 20, 10
H = B ** (D0 + 1)
G = 10**6 * H
L = 100 * G
DELTA = 100 * sum(B**j for j in range(1, D0 + 1))
K = 5 * L - 55 * DELTA


def split_field(value, n):
    """Distribute one field by floor and ceiling, including signed errors."""
    q, r = divmod(value, n)
    return (q + 1,) * r + (q,) * (n - r)


def check_splits():
    assert 50 * 55 * DELTA < H
    count = 0
    # Long boundary, ordinary short boundary, anchored short lower boundary.
    for n, lo, hi, limit in [(6, 100, 500, 55), (5, 50, 400, 44), (5, 100, 400, 55)]:
        for j, lam, e in product(range(lo, hi + 1), range(limit + 1), range(-5, 6)):
            js = split_field(j, n)
            weights = split_field(lam, n)
            errors = split_field(e, n)
            assert 0 <= min(js) <= max(js) <= 100
            assert 0 <= min(weights) <= max(weights) <= 11
            assert -1 <= min(errors) <= max(errors) <= 1
            if n == 5 and lam <= 22:
                assert max(weights) <= 5
            ends = [a * G - b * DELTA + c for a, b, c in zip(js, weights, errors)]
            assert sum(ends) == j * G - lam * DELTA + e
            # In a one-sided row the other boundary is either zero or L.
            # An anchored row instead has five upper endpoints L − 11Δ.
            upper = K // 5 if n == 5 and limit == 55 else L
            assert min(ends) >= 8 * G and max(ends) <= upper - 8 * G
            count += 1
    assert count == 606177
    print(count, "endpoint splits")


def check_upper_guards():
    # A selected digit can have either sign. At a simultaneous guard
    # the ten nonselected digits contribute −100 times a total in [0,50].
    assert 12 + 10 * (B + 501) + 5500 < 12 * B
    count = 0
    for total, carry in product(range(51), range(-12, 13)):
        assert (5500 - 100 * total + carry) % B != 0
        count += 1
    print(count, "upper guard digit and carry cases")


def boxes(start, stop, size):
    """Partition [start, stop) into maximal aligned dyadic intervals."""
    while start < stop:
        width = start & -start if start else size
        while start + width > stop:
            width //= 2
        yield start, width
        start += width


def check_boxes():
    count = 0
    for radix, digits in [(2, 5), (4, 3), (8, 2)]:
        size = radix**digits
        places = [radix**j for j in range(digits)]
        for lo in range(size):
            for hi in range(lo + 1, size + 1):
                pieces = list(boxes(lo, hi, size))
                assert sum(w for _, w in pieces) == hi - lo
                assert all(start % width == 0 for start, width in pieces)
                widths = [w for _, w in pieces]
                assert max(widths.count(w) for w in widths) <= 2
                for start, width in pieces:
                    # Independently take each digit from any input in this
                    # box. This includes every mixing across five slots,
                    # since each place is assigned to just one slot.
                    target = set(range(start, start + width))
                    choices = [{(x // place % radix) * place for x in target}
                               for place in places]
                    assert {sum(parts) for parts in product(*choices)} == target
                    count += 1
    assert count == 19011
    print(count, "dyadic boxes with independent digit choices")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_middle()
    check_splits()
    check_upper_guards()
    check_boxes()
