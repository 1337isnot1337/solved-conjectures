#!/usr/bin/env python3
"""Check pair, column and support estimates for Féray's word at small n.

This is a separate exact calculation using symmetric-group character tables.
The Lean proof itself does not assume their partition parametrization.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod


def partitions(n, cap):
    if n == 0:
        yield ()
    for part in range(min(n, cap), 0, -1):
        for tail in partitions(n - part, part):
            yield (part,) + tail


@cache
def character(shape, cycles):
    """Remove the next rim hook by decreasing one shifted row length."""
    if not cycles:
        return int(not shape)
    k = cycles[0]
    beta = [length + len(shape) - 1 - i for i, length in enumerate(shape)]
    total = 0
    for i, old in enumerate(beta):
        new = old - k
        if new < 0 or new in beta:
            continue
        height = sum(new < entry < old for entry in beta)
        reduced = sorted(beta[:i] + [new] + beta[i + 1:], reverse=True)
        rows = [v - len(shape) + 1 + j for j, v in enumerate(reduced)]
        total += (-1) ** height * character(tuple(v for v in rows if v), cycles[1:])
    return total


def centralizer(cycles):
    return prod(k**m * factorial(m) for k, m in Counter(cycles).items())


def square(cycles):
    out = []
    for k in cycles:
        out.extend((k,) if k % 2 else (k // 2, k // 2))
    return tuple(sorted(out, reverse=True))


def sign(cycles):
    return (-1) ** (sum(cycles) - len(cycles))


def low_values(cycles):
    f = cycles.count(1)
    p = square(cycles).count(1)
    return (1, f - 1, (f*f - 4*f + p) // 2, (f*f - 2*f + 2 - p) // 2)


def support_sizes(n, columns):
    """Average both twists over S_(n-r) to find the first nonzero fixed space."""
    sizes = [None] * len(columns)
    for r in range(n + 1):
        order = factorial(n - r)
        types = [(c + (1,) * r, order // centralizer(c), sign(c))
                 for c in partitions(n - r, n - r)]
        for j, size in enumerate(sizes):
            if size is not None:
                continue
            for twist in (0, 1):
                total = sum(columns[c][j] * count * s**twist for c, count, s in types)
                assert total >= 0 and total % order == 0
                if total:
                    sizes[j] = r
                    break
    assert None not in sizes
    return sizes


def overlap_sums(cycles):
    """Enumerate subsets for one representative, with one bit per letter."""
    n = sum(cycles)
    starts = []
    offset = 0
    for length in cycles:
        starts.extend([1 << (offset + (j + 1) % length) for j in range(length)])
        offset += length
    images = [0] * (1 << n)
    counts = Counter()
    for mask in range(1 << n):
        if mask:
            bit = mask & -mask
            images[mask] = images[mask ^ bit] | starts[bit.bit_length() - 1]
        exits = (images[mask] & ~mask).bit_count()
        counts[mask.bit_count(), exits] += 1
    sums = [Fraction(0) for _ in range(n + 1)]
    for (r, m), count in counts.items():
        assert count <= (r * (m + len(cycles)))**r * n**m
        sums[r] += Fraction(count, comb(n - r, m))
    return sums


def check_support(n, classes, columns, degree):
    sizes = support_sizes(n, columns)
    for r, count in Counter(sizes).items():
        assert count <= 2 * r**r
    for s, d, r in zip(classes, degree, sizes, strict=True):
        assert r == n - max(s[0], len(s))
        assert 2**((r + 1) // 2) <= d <= n**r
        if 2*r <= n:
            assert comb(n, r) <= (r + 1) * d
    trials = 0
    for c, row in columns.items():
        sums = overlap_sums(c)
        for x, d, r in zip(row, degree, sizes, strict=True):
            assert comb(n, r) * abs(x) <= d * sums[r]
            if 0 < 4*r <= n:
                assert sums[r] <= (4 * (r + len(c) + 1)**3)**r
                assert abs(x) <= (8 * (r + len(c) + 1)**4)**r
            trials += 1
    return trials


def check_degree(n):
    classes = list(partitions(n, n))
    smaller = list(partitions(n - 2, n - 2))
    columns = {c: tuple(character(s, c) for s in classes) for c in classes}
    degree = columns[(1,) * n]
    assert all(d > 0 for d in degree) and sum(d*d for d in degree) == factorial(n)
    tests = 0
    for c, col in columns.items():
        assert sum(x*x for x in col) == centralizer(c) <= n ** len(c)
        # The asymptotic cutoff is huge at small n. Test the same argument
        # at every sorted prefix, including ties, to keep the tails nonempty.
        values = zip(degree, col, columns[square(c)])
        running = Fraction(0)
        for d, x, y in sorted(values, reverse=True):
            running += Fraction(abs(x*y), d)
            assert (d * running)**2 <= centralizer(c) * centralizer(square(c))
            tests += 1
    excluded = set()
    for b in (0, 1):
        hits = [tuple(sign(c)**b * low_values(c)[k] for c in classes) for k in range(4)]
        for j, shape in enumerate(classes):
            row = tuple(columns[c][j] for c in classes)
            # Average over the pointwise stabilizer, including both twists.
            mult = sum(Fraction(sign(c)**b * columns[c + (1, 1)][j], centralizer(c))
                       for c in smaller)
            assert mult == sum(m for m, f in zip((1, 2, 1, 1), hits) if row == f)
            if mult:
                excluded.add(shape)
    assert excluded == {s for s in classes if max(len(s), s[0]) >= n - 2}
    assert len(excluded) == 8
    return len(classes), tests, check_support(n, classes, columns, degree)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this check.")
    columns = tails = subsets = traces = 0
    for n in range(6, 15):
        count, tested, checked = check_degree(n)
        subsets += (1 << n) * count
        traces += checked
        columns += count
        tails += tested
    print(f"Degrees 6–14 passed. {columns} columns, {2*columns} pair multiplicities, "
          f"{tails} nonempty partial tails, {subsets} subsets, {traces} trace bounds.")
