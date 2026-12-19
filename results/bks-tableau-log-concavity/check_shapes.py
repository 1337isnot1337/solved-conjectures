"""Exact finite consistency checks for BKS 8.4. No computation enters the proof."""

from collections import Counter, defaultdict
from math import factorial, prod


def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for rest in partitions(n - j, j):
            yield (j,) + rest


def direct(limit):
    """Enumerate standard tableaux by the cells receiving successive entries."""
    result = defaultdict(Counter)

    def visit(shape, last, major, size):
        result[shape][major] += 1
        if size == limit:
            return
        for row in range(len(shape) + 1):
            width = shape[row] if row < len(shape) else 0
            if row and width == shape[row - 1]:
                continue
            child = shape[:row] + (width + 1,) + shape[row + 1 :]
            visit(child, row, major + size * (row > last), size + 1)

    visit((), -1, 0, 0)
    return result


def hooks(shape):
    columns = [sum(w > j for w in shape) for j in range(shape[0])]
    lengths = Counter(
        w - j + columns[j] - i - 1 for i, w in enumerate(shape) for j in range(w)
    )
    # Twice the half-integer coordinates of particles and holes.
    height = len(shape)
    width = len(columns)
    xs = [2 * (w - i) - 1 for i, w in enumerate(shape)]
    ys = [2 * (j - h) + 1 for j, h in enumerate(columns)]
    assert sorted(xs + ys) == list(range(1 - 2 * height, 2 * width, 2))
    assert lengths == Counter((x - y) // 2 for x in xs for y in ys if x > y)
    assert sum(x for x in xs if x > 0) - sum(y for y in ys if y < 0) == 2 * sum(shape)
    assert all(v * (v + 1) <= 2 * sum(shape) for v in lengths.values())
    return lengths


def coefficients(n, lengths):
    """Evaluate the shifted hook formula in a base larger than its coefficient sum."""
    count, rem = divmod(factorial(n), prod(h**m for h, m in lengths.items()))
    assert not rem and count > 0
    size = (count.bit_length() + 7) // 8
    bits = 8 * size
    # Cancel common factors before doing the integer division.
    num = prod((1 << (bits * j)) - 1 for j in range(1, n + 1) if j not in lengths)
    den = prod(((1 << (bits * h)) - 1) ** (m - 1) for h, m in lengths.items())
    value, rem = divmod(num, den)
    degree = n * (n + 1) // 2 - sum(h * m for h, m in lengths.items())
    assert not rem
    digits = value.to_bytes(size * (degree + 1), "little")
    row = [
        int.from_bytes(digits[i : i + size], "little")
        for i in range(0, len(digits), size)
    ]
    assert sum(row) == count and row == row[::-1] and row[0] == 1
    return row


def check():
    tables = direct(11)
    total = 0
    shapes = 0
    for n in [*range(1, 12), 30]:
        good = 0
        cases = 0
        for shape in partitions(n, n):
            cases += 1
            lengths = hooks(shape)
            row = coefficients(n, lengths)
            if n <= 11:
                shift = sum(i * w for i, w in enumerate(shape))
                actual = {i + shift: v for i, v in enumerate(row) if v}
                assert actual == tables[shape]
                total += sum(row)
                shapes += 1
            if n >= 6 and shape == (n - 2, 2):
                assert row[:3] == [1, 1, 2]
            good += all(
                x * x >= left * right for left, x, right in zip(row, row[1:], row[2:])
            )
        if n == 30:
            assert cases == 5604
            print(f"n = 30: {good}/{cases} log-concave ({good / cases:.7f})")
    print(f"Through n = 11: {shapes} nonempty shapes, {total} standard tableaux")


if __name__ == "__main__":
    check()
