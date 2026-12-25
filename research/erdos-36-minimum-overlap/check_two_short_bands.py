#!/usr/bin/env python3
"""Exact verification of ordinary exchanges for two bands of short contacts in Erdős #36."""

import json
import sys
from functools import lru_cache
from itertools import (
    combinations,
    combinations_with_replacement,
    pairwise,
    permutations,
    product,
)
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_prefix_imbalance as prefix
import check_short_shift_dispersion as earlier
from check_four_shift_condition import exchanged
from check_plateau_exchanges import correlate_heights, derivative, moves, pairs, require

SCALE = 10**10


@lru_cache(None)
def cyclic(size):
    n = 2 * size + 1
    if size == 2:
        eq, ub = earlier.population()
        patterns = earlier.PATTERNS
        red = tuple(a[0] for w, a in patterns)
        mags = tuple(tuple(int(i >= w) for w, a in patterns) for i in (1, 2))
        return eq, ub, red, mags, patterns
    patterns = tuple(product(range(1, n + 1), product((0, 1), repeat=n)))
    red = tuple(a[0] for w, a in patterns)
    eq = [(tuple(2 * r - 1 for r in red), 0)]
    ub = [(tuple(25 * r for r in red), 66)]
    flags = tuple(tuple(int(j >= w) for w, a in patterns) for j in range(n))
    mags = flags[1 : size + 1]
    basis = tuple(tuple(int(i == j) for j in range(size)) for i in range(size))
    sites = (
        ((0,) * size,) + basis + tuple(tuple(-x for x in u) for u in reversed(basis))
    )
    for j in range(1, n):
        eq.append((tuple(a[j] - a[0] for w, a in patterns), 0))
    for j in range(1, size + 1):
        eq.append((tuple(int(j >= w) + int(n - j >= w) - 1 for w, a in patterns), 0))
    seen = {}
    for i, j in permutations(range(n), 2):
        gap = tuple(x - y for x, y in zip(sites[j], sites[i], strict=True))
        for x, y, z in product((0, 1), repeat=3):
            key = gap, x, y, z
            row = tuple(
                int(a[i] == x and a[j] == y and (j >= w) - (i >= w) + (j < i) == z)
                for w, a in patterns
            )
            if key in seen:
                eq.append(
                    (tuple(u - v for u, v in zip(row, seen[key], strict=True)), 0)
                )
            else:
                seen[key] = row
                if x == 1 and y == 0:
                    ub.append((row, 1))
    return tuple(eq), tuple(ub), red, mags, patterns


def local(signs, tail):
    # tail is the folded index of the long contact, or 0 in the all-short pair.
    size = len(signs)
    n = 2 * size + 1
    eq, ub, red, mags, patterns = cyclic(size)
    gains = []
    defects = []
    columns = []
    for i, s in enumerate(signs, 1):
        j = i * s * (-1 if i == tail else 1)
        hit = []
        gain = []
        diff = []
        col = []
        for w, a in patterns:
            forward = int((j % n < w) == (s > 0))
            backward = int((-j % n < w) == (s < 0))
            plus = a[0] * (1 - a[j]) * forward
            minus = a[0] * (1 - a[-j]) * backward
            hit.append(plus)
            diff.append(plus - minus)
            gain.append((1 - 2 * a[0]) * ((1 - a[j]) * forward - a[-j] * backward))
            col.append(
                abs(a[i] - a[0]) * (1 + (i < w))
                + abs(a[-i] - a[0]) * (1 + (n - i >= w))
            )
        eq += ((tuple(hit), 1),)
        gains.append(gain)
        defects.append(diff)
        if i != tail:
            columns.append(col)
    if tail:
        columns.append([3] * len(red))
        ub += (
            (
                tuple(
                    100 * u + 129 * r for u, r in zip(gains[tail - 1], red, strict=True)
                ),
                250,
            ),
        )
    for i, j in permutations(range(size), 2):
        if signs[i] == signs[j]:
            continue
        if i < j:
            ub += (
                (tuple(x + y for x, y in zip(defects[i], defects[j], strict=True)), 1),
            )
        if j + 1 == tail:
            ub += (
                (
                    tuple(
                        25 * (x + y + t) - 4 * r
                        for x, y, t, r in zip(
                            gains[i], gains[j], mags[i], red, strict=True
                        )
                    ),
                    0,
                ),
            )
    return eq, ub, gains, columns


def cases():
    for size in (2, 3):
        for tail in range(0 if size == 2 else 1, size + 1):
            for rest in product((1, -1), repeat=size - 1):
                yield (1, *rest), tail


def certify(problem, points, policy, duals):
    eq, ub, gains, cols = problem
    rows = eq + ub
    n = len(gains)
    require(len(points) == len(policy) == n, "simplex dimension")
    scale = sum(points[0])
    for row in policy:
        require(
            len(row) == len(cols)
            and all(type(v) is int and v >= 0 for v in row)
            and sum(row) == 10**6,
            "policy",
        )

    # Contacts and column mixtures are both interpolated on the simplex.
    def dot(a, b):
        return sum(u * v for u, v in zip(a, b, strict=True))

    def combine(matrix, weights):
        return [[dot(w, c) for c in zip(*matrix, strict=True)] for w in weights]

    gradients = combine(gains, points)
    changes = combine(cols, policy)
    den = 6 * scale * 10**6
    for (i, j), dual in zip(
        combinations_with_replacement(range(n), 2), duals, strict=True
    ):
        # Numerator of the symmetrized cross term on the two vertices.
        residue = [
            (x * v + y * u) * SCALE
            for x, y, u, v in zip(
                gradients[i], gradients[j], changes[i], changes[j], strict=True
            )
        ]
        total = 0
        prev = -1
        for k, a in dual:
            require(type(k) is int and prev < k < len(rows), "index")
            require(type(a) is int and (k < len(eq) or a >= 0), "dual sign")
            prev = k
            row, rhs = rows[k]
            total += rhs * a
            for p, c in enumerate(row):
                residue[p] -= den * a * c
        # Population is nonnegative and has total L/m <= 132/25.
        bound = 25 * den * total + 132 * max(0, max(residue))
        require(bound * 2048 < -25 * den * SCALE, "exchange dual failed")


def check_tree(problem, points, tree, level=0):
    require(level <= 20, "subdivision depth")
    if len(tree) == 2:
        certify(problem, points, *tree)
        return 1
    i, j, children = tree
    require(type(i) is int and type(j) is int and 0 <= j < i < len(points), "edge")
    total = 0
    for k, t in zip((i, j), children, strict=True):
        child = [[2 * x for x in v] for v in points]
        child[k] = [x + y for x, y in zip(points[i], points[j], strict=True)]
        total += check_tree(problem, child, t, level + 1)
    return total


def verify(data):
    count = 0
    duals = 0
    for (signs, tail), tree in zip(cases(), data, strict=True):
        n = len(signs)
        unit = [[int(i == j) for j in range(n)] for i in range(n)]
        leaves = check_tree(local(signs, tail), unit, tree)
        count += leaves
        duals += leaves * n * (n + 1) // 2
    return count, duals


def test_encoding():
    """Direct count and slope comparison for every slot order on small boards."""
    count = 0
    for signs, tail in cases():
        size = len(signs)
        eq, ub, gains, cols = local(signs, tail)
        base_eq, base_ub, _, _, patterns = cyclic(size)
        index = {r: i for i, r in enumerate(patterns)}
        for n in range(2, 5):
            L = 2 * n
            for cells in combinations(range(L), n):
                red = sum(1 << j for j in cells)
                blue = (1 << L) - 1 - red
                c = {k: pairs(red, blue, k) for k in range(1 - L, L)}
                m = max(c.values())
                for positions in combinations_with_replacement(range(1, n + 1), size):
                    if any(u == n and i != tail for i, u in enumerate(positions, 1)):
                        continue
                    offsets = (0, *positions, *(L - u for u in reversed(positions)))
                    slots = []
                    for x in range(L):
                        a = tuple((red >> ((x + s) % L)) & 1 for s in offsets)
                        slots.append(index[sum(x + s < L for s in offsets), a])
                    marked = [
                        sign * (L - u if i == tail else u)
                        for i, (sign, u) in enumerate(
                            zip(signs, positions, strict=True), 1
                        )
                    ]
                    for row, b in base_eq:
                        require(sum(row[j] for j in slots) == m * b, "cyclic equality")
                    for row, b in base_ub:
                        require(sum(row[j] for j in slots) <= m * b, "cyclic cap")
                    for row, k, g in zip(eq[-size:], marked, gains, strict=True):
                        require(sum(row[0][j] for j in slots) == c[k], "wrong contact")
                        direct = [
                            2 * derivative(red, blue, k, *moves(red, blue, u))
                            + derivative(red, blue, k, *moves(red, blue, L - u))
                            for i, u in enumerate(positions, 1)
                            if i != tail
                        ]
                        if tail:
                            direct.append(3 * (L - abs(k) - 3 * c[k] - c[-k]))
                        require(
                            [sum(g[j] * col[j] for j in slots) for col in cols]
                            == direct,
                            "wrong response",
                        )
                    if all(c[k] == m for k in marked):
                        for row, b in ub[len(base_ub) :]:
                            require(
                                sum(row[j] for j in slots) <= m * b,
                                "prefix consequence",
                            )
                    count += 1
    return count


BASE = (
    "101010110011101101101010110001111111100011110111101111011100"
    "010000000000000000000100000111001000011111001110101100011011"
)


def test_family():
    for d, h in ((4, 1), (1, 0)):
        a = [
            int(v) ^ int(j < h and i in (69, 87))
            for i, v in enumerate(BASE)
            for j in range(d)
        ]
        length = len(a)
        require(length == 120 * d and sum(a) == 60 * d, "mass")
        if h:
            require(sum(x != y for x, y in pairwise(a)) == 50, "jump count")
        expected = (
            {-3 * d, 3 * d}
            | set(range(-24 * d - h, 1 - 24 * d))
            | set(range(60 * d, 62 * d + 1))
        )
        original = correlate_heights(a, 1)
        require(max(original) == 28 * d, "original peak")
        require(
            {i + 1 - length for i, x in enumerate(original) if x == 28 * d} == expected,
            "active set",
        )
        terms = [(3 * d, 2), (117 * d, 1), (24 * d, 2), (96 * d, 1)]
        moved = correlate_heights(exchanged(a, 24, terms), 24)
        require(
            max(moved) == moved[length - 1 + 9 * d] == 15721 * d - 18 * h,
            "improved peak",
        )
        if h:
            covered = set()
            for k in (-97, -96, -12, 12, 240, 241, 243, 244, 245, 247, 248):
                for i, x in enumerate(a):
                    if 0 <= i + k < length and x and not a[i + k]:
                        covered.update((i, i + k))
            require(len(covered) == length, "maximizing endpoints")


if __name__ == "__main__":
    print(
        "Prefix certificates",
        prefix.verify(json.loads((HERE / "prefix-imbalance.json").read_text())),
    )
    print(
        "Leaves and exchange certificates",
        verify(json.loads((HERE / "two-short-bands.json").read_text())),
    )
    print("Direct signed cases", test_encoding())
    test_family()
    print("Checked the example on both rays and all endpoint classes.")
