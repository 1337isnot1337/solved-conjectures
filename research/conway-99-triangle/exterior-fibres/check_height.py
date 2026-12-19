"""Replay 36 rejected local patterns using only integer arithmetic."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from sys import argv

SOURCE = "2bfe41fb58020a5e035ded7ada6ae2b286b2d192650dab37e53a52625a2b8eaa"


def host(d, edges):
    """Fill the complete cross-pair quotas with fresh points in lexicographic order."""
    rows = [0] * 6

    def add(i, j):
        assert i != j and not rows[i] >> j & 1
        rows[i] |= 1 << j
        rows[j] |= 1 << i

    for t in (0, 3):
        for i, j in combinations(range(t, t + 3), 2):
            add(i, j)
    for i in range(d):
        add(i, i + 3)
    for i, j in product(range(3), range(3, 6)):
        k = 2 - (rows[i] >> j & 1) - (rows[i] & rows[j]).bit_count()
        for _ in range(k):
            rows.append(0)
            add(i, len(rows) - 1)
            add(j, len(rows) - 1)
    assert len(rows) == 24 - 5 * d
    for edge in edges.split(","):
        i, j = map(int, edge.split("-"))
        assert 6 <= i < j < len(rows)
        add(i, j)
    return rows


def check(rows, weights):
    size = len(rows)
    degree = [14 - row.bit_count() for row in rows]

    def gram(i, j):
        return 12 * (i == j) + 2 - (rows[i] >> j & 1) - (rows[i] & rows[j]).bit_count()

    assert all(gram(i, i) == degree[i] >= 0 for i in range(size))
    assert all(gram(i, j) >= 0 for i, j in combinations(range(size), 2))
    assert all(gram(i, j) == 0 for i, j in combinations(range(6), 2))
    assert all(6 <= j < size for j in weights)
    n = degree[:6] + [99 - size - sum(degree[:6])]
    s = [sum(gram(i, j) for j in weights) for i in range(6)]
    s.append(sum(degree[j] for j in weights) - sum(s))
    gap = sum(gram(i, j) for i in weights for j in weights)
    for a, b in zip(n, s):
        q, r = divmod(b, a)
        gap -= a * q * q + (2 * q + 1) * r
    if gap == 0:
        assert n == [8, 7, 7, 8, 7, 7, 36] and s == [4, 4, 3, 4, 4, 3, 91]
        assert weights.count(14) == 2 and gram(3, 14) == 1 and s[3] < n[3]
    return gap


def main():
    source = None
    if len(argv) == 2:
        data = Path(argv[1]).read_bytes()
        assert sha256(data).hexdigest() == SOURCE
        source = data.splitlines()
    seen, counts, mass = set(), Counter(), Counter()
    for line in Path(__file__).with_name("weights.txt").read_text().splitlines():
        row, multiplicity, d, gap, edges, chosen = line.split()
        row, multiplicity, d, gap = map(int, (row, multiplicity, d, gap))
        assert row not in seen
        seen.add(row)
        rows = host(d, edges)
        if source is not None:
            assert list(map(int, source[row - 1].split())) == [6, multiplicity, *rows]
        assert gap == check(rows, list(map(int, chosen.split(",")))) <= 0
        assert (gap == 0) == (row == 328)
        if row == 147:
            sites = [7, 9, 10, 12, 13, 16, 17, 18, 20, 22]
            assert len(sites) == 10 and sum(rows[i] >> j & 1 for i, j in combinations(sites, 2)) == 11
        counts[d] += 1
        mass[d] += multiplicity
    assert counts == {0: 12, 1: 20, 2: 4} and mass == {0: 155, 1: 85, 2: 17}
    print("36 exclusions, weight 257. Compared with original file:", source is not None)


if __name__ == "__main__":
    main()
