"""Exact end cases and optional finite checks for BKS 8.1 and 8.3(1).

The proof for m <= 4 uses a finite-difference certificate on unbounded
residue classes. Enumerating other shapes is only a consistency test.
"""

import itertools
from collections import Counter
from functools import lru_cache
from math import factorial, lcm, prod


def partitions(n, cap):
    if not n:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for p in partitions(n - i, i):
            yield (i,) + p


def hooks(a):
    return [
        x - j + sum(y >= j for y in a[i:])
        for i, x in enumerate(a)
        for j in range(1, x + 1)
    ]


def data(a):
    m = sum(a)
    h = hooks(a)
    h.remove(1)
    c = [i - x for i, x in enumerate(a, 1)] + list(range(len(a) + 1, m + 1))
    return h, c, sum(c) - sum(h) - 1


@lru_cache(None)
def den(h, j):
    if j < 0:
        return 0
    if not h:
        return int(j == 0)
    return den(h[1:], j) + den(h, j - h[0])


def run(a):
    h, c, b = data(a)
    h = tuple(h)
    m = sum(a)
    d = m - 2
    # u=k-L, v=mL+b-2k, L >= 16.
    # The comparison before the first numerator exponent is automatic.
    assert min(c) >= -3 and max(c) <= 4 and -4 <= b <= 0

    def diff(L, k):
        total = den(h, k)
        for i, x in enumerate(c):
            total -= den(h, k - L - x)
            for y in c[:i]:
                total += den(h, k - 2 * L - x - y)
        return total

    def negative(L, v):
        if a == (2, 2):
            return v == 0
        if a == (2, 1, 1):
            return v == 0 and L % 2 == 0
        if a == (4,):
            return v == 2 and L % 2 == 0
        return False

    # u >= 20 or v >= 44 implies L >= 16 whenever u>=-3.
    period = 2 * d * lcm(*h)
    assert period <= 48
    count = 0
    for u in range(-3, 20 + period):
        for v in range(44 + period):
            L, r = divmod(2 * u + v - b, d)
            if r or L < 16:
                continue
            neg = negative(L, v)
            assert not neg or v < 44
            nu = d + 1 if u >= 20 else 1
            nv = d + 1 if v >= 44 else 1

            def val(i, j, L=L, u=u, neg=neg):
                t = L + (2 * i + j) * (period // d)
                x = diff(t, t + u + i * period)
                return -1 - x if neg else x

            table = [[val(i, j) for j in range(nv)] for i in range(nu)]
            for _ in range(nu):
                row = table[0]
                for _ in range(nv):
                    assert row[0] >= 0, (a, u, v, L, table)
                    row = [z - y for y, z in itertools.pairwise(row)]
                table = [
                    [z - y for y, z in zip(a1, a2)]
                    for a1, a2 in itertools.pairwise(table)
                ]
            count += 1
    print(a, h, c, b, period, count)


# The forty exceptions in BKS, p.24, up to transposition.
special = [
    (3, 3, 2),
    (4, 2, 2),
    (4, 4, 2),
    (4, 4, 1, 1),
    (5, 3, 3),
    (7, 5),
    (6, 2, 1, 1, 1, 1),
    (5, 5, 2),
    (5, 5, 1, 1),
    (5, 3, 2, 2),
    (4, 4, 3, 1),
    (4, 4, 2, 2),
    (7, 3, 3),
    (8, 6),
    (6, 6, 2),
    (6, 6, 1, 1),
    (5, 5, 2, 2),
    (5, 3, 3, 3),
    (4, 4, 4, 2),
    (11, 5),
    (10, 6),
    (9, 7),
    (7, 7, 2),
    (7, 7, 1, 1),
    (6, 6, 4),
    (6, 6, 1, 1, 1, 1),
    (6, 5, 5),
    (5, 5, 3, 3),
    (12, 6),
    (11, 7),
    (10, 8),
    (15, 5),
    (14, 6),
    (11, 9),
    (16, 6),
    (12, 10),
    (18, 6),
    (14, 10),
    (20, 6),
    (22, 6),
]


def transpose(a):
    return tuple(sum(x >= i for x in a) for i in range(1, a[0] + 1))


def exceptional(a):
    L = a[0]
    t = a[1:]
    return (
        (L >= 2 and len(a) > 1 and a[-1] == L)
        or (t == (2, 2) and L >= 6)
        or (
            L % 2 == 0
            and ((t == (2,) and L >= 4) or (t == (4,) and L >= 6) or t == (2, 1, 1))
        )
        or a in special
    )


def direct(a):
    # Integer-base hook formula as in the checker for #1700.
    n = sum(a)
    h = hooks(a)
    count, rem = divmod(factorial(n), prod(h))
    assert count > 0 and not rem
    bits = 8 * ((count.bit_length() + 7) // 8)
    m = Counter(h)
    num = prod((1 << (bits * i)) - 1 for i in range(1, n + 1) if i not in m)
    deno = prod(((1 << (bits * i)) - 1) ** (j - 1) for i, j in m.items())
    value, rem = divmod(num, deno)
    assert not rem
    length = n * (n + 1) // 2 - sum(h) + 1
    data = value.to_bytes(length * (bits // 8), "little")
    row = [
        int.from_bytes(data[i : i + bits // 8], "little")
        for i in range(0, len(data), bits // 8)
    ]
    assert sum(row) == count and row == row[::-1]
    b = transpose(a)
    dips = [i for i in range(1, (length + 1) // 2) if row[i] < row[i - 1]]
    assert bool(dips) == (exceptional(a) or exceptional(b)), (a, dips)
    if min(len(a), a[0]) > 1 and a[-1] == a[0] and n > 30:
        assert dips == [1] and row[0] == 1 and row[1] == 0 and row[2] > 0
    return bool(dips)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for m in (3, 4):
        for a in partitions(m, m):
            run(a)
    assert len(set(special)) == 40
    assert all(direct(a) for a in special)
    count = bad = 0
    for n in range(1, 31):
        for a in partitions(n, n):
            bad += direct(a)
            count += 1
    print(f"Through 30: {count} shapes, {bad} with a dip")
    rectangles = 0
    for height in range(2, 11):
        for width in range(height, 100 // height + 1):
            if height * width > 30:
                assert direct((width,) * height)
                rectangles += 1
    print(f"Rectangles of area 31 to 100 up to transpose: {rectangles}")


if __name__ == "__main__":
    main()
