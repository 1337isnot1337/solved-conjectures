"""Finite checks for the skew-tableau major-index proof. Run with Python 3."""

from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial


def compositions(n):
    if not n:
        yield ()
    for k in range(1, n + 1):
        for tail in compositions(n - k):
            yield (k,) + tail


def diagrams(n):
    # Remove empty lines. Consecutive rows then overlap in 0 through min(a,b)
    # columns, with 0 meaning the second row ends just before the first starts.
    for lengths in compositions(n):
        choices = [range(min(a, b) + 1) for a, b in zip(lengths, lengths[1:])]
        for overlaps in product(*choices):
            mu = [0] * len(lengths)
            for i in reversed(range(len(overlaps))):
                mu[i] = mu[i + 1] + lengths[i + 1] - overlaps[i]
            yield tuple(a + b for a, b in zip(mu, lengths)), tuple(mu)


def tableaux(lam, mu):
    ends = list(mu)
    word = []

    def visit():
        if len(word) == n:
            yield tuple(word)
        for i, end in enumerate(ends):
            if end < lam[i] and (not i or end < ends[i - 1]):
                ends[i] += 1
                word.append(i)
                yield from visit()
                word.pop()
                ends[i] -= 1

    n = sum(lam) - sum(mu)
    yield from visit()


def insertion_shape(word, height):
    lines = [[] for _ in range(height)]
    for label, row in enumerate(word):
        lines[row].append(label)
    rows = []
    for line in reversed(lines):
        for x in line:
            for row in rows:
                j = bisect_left(row, x)
                if j == len(row):
                    row.append(x)
                    break
                x, row[j] = row[j], x
            else:
                rows.append([x])
    return tuple(map(len, rows))


def major(word):
    return sum(i for i, (a, b) in enumerate(zip(word, word[1:]), 1) if a < b)


@cache
def straight(shape):
    return Counter(major(w) for w in tableaux(shape, (0,) * len(shape)))


def determinant_check(lam, mu, total, first, second):
    s = [x - i for i, x in enumerate(mu)]
    h = len(s)
    m = []
    for i, x in enumerate(lam):
        gaps = [x - i - y for y in s]
        a = [Fraction(1, factorial(k)) if k >= 0 else 0 for k in gaps]
        m.append(a + [v * k for v, k in zip(a, gaps)])
    det = 1
    for i in range(h):
        pivot = m[i][i]  # The leading principal minors are skew counts.
        det *= pivot
        m[i] = [Fraction(v, pivot) for v in m[i]]
        for j in range(h):
            if i != j and m[j][i]:
                m[j] = [v - m[j][i] * w for v, w in zip(m[j], m[i])]
    n = sum(lam) - sum(mu)
    assert det * factorial(n) == total
    tr2 = comm = 0
    for i, j in product(range(h), repeat=2):
        z = m[i][h + j] * m[j][h + i]
        assert i == j or z <= 0
        tr2 += z
        comm -= (s[i] - s[j]) ** 2 * z
    assert 2 * first == total * (tr2 - n)
    assert 2 * (total * second - first**2) == total**2 * (n**2 - tr2 - comm)
    assert 0 <= total * second - first**2 <= total**2 * n * (n - 1)


def check(lam, mu):
    counts = Counter()
    for word in tableaux(lam, mu):
        shape = insertion_shape(word, len(mu))
        counts[shape, major(word)] += 1
    shapes = Counter()
    for (shape, _), amount in counts.items():
        shapes[shape] += amount
    total = sum(shapes.values())
    first = second = 0
    for shape, amount in shapes.items():
        expected = straight(shape)
        size = sum(expected.values())
        assert amount % size == 0
        for k, value in expected.items():
            assert counts[shape, k] * size == amount * value
        c = sum(x * (x - 1 - 2 * i) // 2 for i, x in enumerate(shape))
        first += amount * c
        second += amount * c**2
    determinant_check(lam, mu, total, first, second)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for n in range(1, 8):
        sizes = [check(lam, mu) for lam, mu in diagrams(n)]
        print(f"n={n}: {len(sizes)} diagrams, {sum(sizes)} tableaux", flush=True)
