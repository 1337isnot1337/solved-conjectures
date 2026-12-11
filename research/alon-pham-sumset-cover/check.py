"""Exhaust small labeling instances and the dyadic selection on small cyclic groups."""

from collections import Counter
from itertools import product


def check_labels(b, m):
    modulus = 2 * b * b
    s = b << m
    for rows in product(range(1 << m), repeat=b):
        points = [
            (i, i * i, 2 * z + ((z & ~row).bit_count() % 2))
            for i, row in enumerate(rows)
            for z in range(1 << m)
        ]
        counts = Counter(
            ((i + u) % modulus, (j + v) % modulus, w ^ y)
            for i, j, w in points
            for u, v, y in points
        )
        assert len(set(points)) == s
        assert len(counts) <= (b + 1) * s
        for i, row in enumerate(rows):
            for j in range(m):
                x = (2 * i, 2 * i * i, 2 << j)
                assert counts[x] == ((row >> j) & 1) * (1 << m)
    return 1 << (b * m)


def check_bands(n):
    for mask in range(1, 1 << n):
        a = [i for i in range(n) if mask >> i & 1]
        s = len(a)
        levels = s.bit_length()
        counts = Counter((x + y) % n for x in a for y in a)
        mass = 0
        good = False
        for i in range(levels):
            h = 1 << i
            band = [x for x, r in counts.items() if h * r <= s < 2 * h * r]
            weight = sum(counts[x] for x in band)
            mass += weight
            if h * s <= 2 * len(counts) and 2 * levels * weight >= s * s:
                assert max(1, h // 2) * s <= len(counts)
                assert 2 * levels * len(band) >= h * s
                assert all(counts[x] * (2 * h) >= s for x in band)
                good = True
        assert good and mass == s * s
    return (1 << n) - 1


if __name__ == "__main__":
    cases = [(1, 1), (1, 5), (2, 4), (3, 3), (4, 2), (5, 2)]
    print("Labelings:", sum(check_labels(*case) for case in cases))
    print("Cyclic subsets:", sum(check_bands(n) for n in range(1, 14)))
