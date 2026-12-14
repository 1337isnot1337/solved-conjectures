"""Finite algebra checks for the uniform local estimate. No cutoff in the proof."""

from collections import Counter
from itertools import accumulate
from math import comb


def partitions(n, cap):
    if not n:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for rest in partitions(n - j, j):
            yield (j,) + rest


def check(shape):
    n = sum(shape)
    if shape[0] < len(shape):
        shape = tuple(sum(w > j for w in shape) for j in range(shape[0]))
    width = shape[0]
    m = n - width
    heights = [sum(w > j for w in shape) for j in range(width)]
    cells = [(i, j) for i, w in enumerate(shape) for j in range(w)]
    hooks = [shape[i] - j + heights[j] - i - 1 for i, j in cells]
    contents = Counter(j - i for i, j in cells)

    # Laurent coefficients, including the constant term, at all frequencies.
    lhs = Counter(hooks)
    lhs.update(-h for h in hooks)
    rhs = contents.copy()
    rhs.update({-k: v for k, v in contents.items()})
    for x, r in contents.items():
        for y, s in contents.items():
            a = r * s
            rhs[x - y] -= 2 * a
            rhs[x - y + 1] += a
            rhs[x - y - 1] += a
    assert rhs == lhs

    # Delete the longest row and cancel the corresponding numerator factors.
    row = hooks[:width]
    lower = hooks[width:]
    assert len(set(row)) == width
    assert sum(row) - comb(width + 1, 2) == m
    extra = sum(h > width for h in row)
    assert extra**2 <= m
    remaining = sorted(set(range(1, n + 1)) - set(row))
    assert len(remaining) == m
    assert all(j > n - 2 * m for j in remaining)
    assert all(h <= j for j, h in enumerate(sorted(lower), 1))
    d = sum(remaining) - sum(lower)
    assert d == comb(n + 1, 2) - sum(hooks)
    assert 0 <= d <= m * n
    assert bool(d) == bool(m)
    delta = sum(j * j for j in remaining) - sum(h * h for h in lower)
    assert 0 <= delta <= m * n * n
    if n >= 16:
        assert 8 * delta >= m * n * n


def subset_polynomials(limit):
    # Evaluate the subset identity at a base exceeding every coefficient.
    q = 1 << (limit + 1)
    products = list(
        accumulate((q**j - 1 for j in range(1, limit + 1)), int.__mul__, initial=1)
    )
    sums = [1]
    count = 0
    for n in range(1, limit + 1):
        sums.append(0)
        for j in range(n, 0, -1):
            sums[j] += sums[j - 1] * q**n
        for k, value in enumerate(sums):
            assert (
                value * products[k] * products[n - k]
                == q ** comb(k + 1, 2) * products[n]
            )
            count += 1
    return count


if __name__ == "__main__":
    total = 0
    for size in range(1, 26):
        for lam in partitions(size, size):
            check(lam)
            total += 1
    print(
        f"Verified content, row and variance identities for {total} shapes through 25."
    )
    print(f"Verified {subset_polynomials(24)} subset polynomials through 24.")
