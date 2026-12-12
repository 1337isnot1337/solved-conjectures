#!/usr/bin/env python3
"""Verify the equation file. With --emit print the list as rows of ternary digits."""

import argparse
import sys
from collections import Counter
from itertools import permutations, product
from pathlib import Path

DATA = Path(__file__).with_name("equations.txt")
PIVOTS = (0, 1, 3, 10)  # zero-based indices of four independent spatial types
K = 1646
M = 31
SIZE = 2 * K + 3


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def dot(masks, x):
    pos, neg = masks
    return ((pos & x).bit_count() - (neg & x).bit_count()) % 3


def spatial(types, multiplicities):
    return tuple(
        sum(x * y for x, y in zip(row, multiplicities, strict=True)) % 3
        for row in zip(*types, strict=True)
    )


def read_data(path):
    first, *rows = path.read_text(encoding="ascii").splitlines()
    codes = list(map(int, first.split()))
    require(len(set(codes)) == len(codes) == M, "bad type count")
    require(min(codes) >= 1 and max(codes) <= 80, "bad type code")
    vectors = list(product(range(3), repeat=4))
    types = [vectors[i] for i in codes]
    basis = [types[i] for i in PIVOTS]
    require(len({spatial(basis, c) for c in vectors}) == 81, "dependent pivots")
    require(len(rows) == K, "bad equation count")

    equations = []
    labels = [(0,) * (M + 1)] * 3
    for row in rows:
        word, *entries = row.split()
        require(len(word) == M + 1 and set(word) <= set("012"), "bad direction")
        d = tuple(map(int, word))
        require(not any(spatial(types, d[:-1])), "direction outside the kernel")
        masks = [0, 0]
        for column in map(int, entries):
            require(1 <= abs(column) <= len(labels), "forward reference")
            bit = 1 << (abs(column) - 1)
            require(not ((masks[0] | masks[1]) & bit), "duplicate column")
            masks[column < 0] |= bit
        equations.append(tuple(masks))
        labels.extend([d, tuple((-x) % 3 for x in d)])
    return types, equations, labels


def solutions(equations):
    # Bit j of x selects column j. Keep the empty selection throughout.
    live = list(range(8))
    counts = Counter()
    tested = 0
    for step, masks in enumerate(equations):
        bit = 1 << (3 + 2 * step)
        both = 3 * bit
        nxt = []
        tested += len(live) - 1
        for x in live:
            value = dot(masks, x)
            if value == 1:
                nxt.extend((x | bit, x | (2 * bit)))
            elif value == 2:
                nxt.append(x | both)
            else:
                nxt.append(x)
        counts[len(nxt) - len(live)] += 1
        live = nxt
    require(counts == {2: 1207, 3: 439}, "unexpected splitting counts")
    require(len(set(live)) == len(live) == 3739 and 0 in live, "solution count")
    require(tested == 2815333, "prefix count")
    return [x for x in live if x], tested


def totals(labels, live):
    # Sum the original column labels from scratch, including the height.
    masks = [
        tuple(sum(1 << j for j, c in enumerate(row) if c == a) for a in (1, 2))
        for row in zip(*labels, strict=True)
    ]
    return Counter(tuple(dot(pair, x) for pair in masks) for x in live)


def omega(u, v):
    return (u[0] * v[1] - u[1] * v[0] + u[2] * v[3] - u[3] * v[2]) % 3


def inspect(types, label):
    require(not any(spatial(types, label[:-1])), "nonzero spatial sum")
    terms = [
        v for v, n in zip(types, label[:-1], strict=True) for _ in range(n)
    ]
    require(len(terms) <= 6, "unexpected multiplicity pattern")
    # The other factors are central. Include the unique empty permutation.
    orders = set(permutations(terms))
    heights = set()
    for order in orders:
        total = (0, 0, 0, 0)
        h = label[-1]
        for v in order:
            h = (h + 2 * omega(total, v)) % 3
            total = tuple((x + y) % 3 for x, y in zip(total, v, strict=True))
        require(not any(total) and h != 0, f"invalid selection at {label}")
        heights.add(h)
    return ("commuting" if len(heights) == 1 else "triangle"), len(orders)


def group_rows(types, equations, labels):
    # Each row gives four symplectic entries, M + K - 4 radical entries, height.
    for i, v in enumerate(types):
        unit = tuple(int(i == j) for j in range(M))
        for _ in range(2):
            yield v + unit + (0,) * (K - 4) + (0,)

    # Equation j is y_j + z_j - f_j = 0. Transpose its coefficients.
    q = [bytearray(K) for _ in range(SIZE)]
    for j, (pos, neg) in enumerate(equations):
        q[3 + 2 * j][j] = q[4 + 2 * j][j] = 1
        for mask, coefficient in ((pos, 2), (neg, 1)):
            while mask:
                bit = mask & -mask
                q[bit.bit_length() - 1][j] = coefficient
                mask ^= bit
    for label, column in zip(labels, q, strict=True):
        a = [(-x) % 3 for x in label[:-1]]
        for j, pivot in enumerate(PIVOTS):
            a[pivot] = (a[pivot] + column[j]) % 3
        yield (0,) * 4 + tuple(a) + tuple(column[4:]) + (label[-1],)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="send group rows to stdout")
    args = parser.parse_args()
    types, equations, labels = read_data(DATA)
    live, tested = solutions(equations)
    frequency = totals(labels, live)
    counts = Counter()
    orders = 0
    for label, n in frequency.items():
        kind, size = inspect(types, label)
        counts[kind] += n
        orders += size * n
    require(orders == 131234, "order count")
    require(len(frequency) == 451, "distinct labels")
    require(counts == {"commuting": 2540, "triangle": 1198}, "profile counts")
    r = M + K - 4
    n = 0
    for row in group_rows(types, equations, labels):
        require(len(row) == r + 5 and max(row) <= 2 and min(row) >= 0, "bad row")
        if args.emit:
            print(bytes(48 + x for x in row).decode("ascii"))
        n += 1
    require(n == 2 * r + 11 == 3357, "wrong length")
    log = sys.stderr if args.emit else sys.stdout
    print(f"{K} equations, {tested} nonempty prefix evaluations", file=log)
    print(f"{len(live)} nonempty solutions, {len(frequency)} distinct labels", file=log)
    print(f"{counts['commuting']} commuting, {counts['triangle']} triangular", file=log)
    print(f"{orders} type orders counted with solution multiplicity", file=log)
    print(f"r = {r}, product-one-free length = {n}, conjectured = {2*r+10}", file=log)


if __name__ == "__main__":
    main()
