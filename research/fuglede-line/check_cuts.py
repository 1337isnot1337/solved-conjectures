"""Exact examples for the mixed residue tests. Run with Python 3.12, no packages."""

from collections import Counter
from itertools import permutations, product
from math import gcd, prod


def ramanujan(k, prime_powers):
    """Sum exp(2 pi i u k / N) over all units u modulo N."""
    value = 1
    for p, power in prime_powers:
        if k % power == 0:
            value *= power - power // p
        elif k % (power // p) == 0:
            value *= -(power // p)
        else:
            return 0
    return value


def is_spectral(rows, cols, prime_powers):
    """The coordinate bases use the same CRT pairing, up to a unit."""
    m = len(rows)
    assert m == len(cols) and m > 0
    powers = [power for _, power in prime_powers]
    n = prod(powers)

    def encode(row):
        return sum(x * (n // w) for x, w in zip(row, powers, strict=True)) % n

    a, b = list(map(encode, rows)), list(map(encode, cols))
    assert len(set(a)) == len(set(b)) == m
    differences = {gcd(x - y, n) for x in a for y in a if x != y}
    # For each row difference d, test the sum of squared absolute values
    # over all its conjugates. Each summand is nonnegative.
    return all(
        sum(ramanujan(d * (z - w), prime_powers) for z in b for w in b) == 0
        for d in differences
    )


def counts(table, field):
    return Counter(row[field] for row in table)


def classes(table, field):
    return [[row for row in table if row[field] == v] for v in counts(table, field)]


def bounds(x, y, field, m):
    rank, rem = divmod(len(x) * len(y), m)
    assert rem == 0
    left = sum(n * len(y) // m for n in counts(x, field).values())
    right = sum(len(x) * t // m for t in counts(y, field).values())
    return rank, left, right


def check_two_cuts(a, b, fields):
    for i, j in permutations(fields, 2):
        for x, y in product(classes(a, i), classes(b, i)):
            rank, left, right = bounds(x, y, j, len(a))
            assert left + right >= rank


def synthetic():
    # Only residue labels are given. Rows of this table need not be distinct
    # after projection. Use moduli 5, 11 and 7 for the three row/column labels.
    a = [((x + y) % 2, x, y) for x, y in product(range(8), range(4))]
    b = [
        (i, j, k)
        for i, j, k in product(range(4), range(2), range(2))
        for _ in range(2 + (-1) ** (i + j + k))
    ]
    assert len(a) == len(b) == 32
    check_two_cuts(a, b, range(3))
    for x, y in product(classes(a, 0), classes(b, 0)):
        assert bounds(x, y, 1, 32) == (4, 0, 4)
        for child in classes(y, 1):
            assert bounds(x, child, 2, 32) == (2, 0, 1)
    print("32 labels: every ordered pair passes, the third cut gives 0 + 1 < 2")


def fractional_sum(a, b, i, j):
    m = len(a)
    total = sum(
        (s * t) % m
        for s in counts(a, i).values()
        for t in counts(b, j).values()
    )
    assert total % m == 0
    return total // m


def examples():
    powers = [(7, 49), (11, 121), (2, 2), (3, 3), (5, 5)]
    labels = list(product(range(2), range(3), range(5)))
    a = [(x if c == 0 else 3, y if c else 5, c, x, y) for c, x, y in labels]
    b = [(y, x, c, x, y) for c, x, y in labels]
    assert is_spectral(a, b, powers)
    check_two_cuts(a, b, range(2))
    assert (fractional_sum(a, b, 0, 1), fractional_sum(a, b, 1, 0)) == (6, 15)
    # Check that the character-sum test rejects a nonorthogonal pair.
    changed = b.copy()
    changed[0] = (6, 10, 0, 0, 0)
    assert not is_spectral(a, changed, powers)
    print("30-point spectral pair: crossed fractional sums 6 and 15")

    a = [(x, 0, x) for x in range(2)]
    b = [(0, x, x) for x in range(2)]
    assert is_spectral(a, b, powers[:3])
    check_two_cuts(a, b, range(2))
    assert (fractional_sum(a, b, 0, 1), fractional_sum(a, b, 1, 0)) == (2, 0)
    print("2-point spectral pair: global inequality sharp")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    synthetic()
    examples()
