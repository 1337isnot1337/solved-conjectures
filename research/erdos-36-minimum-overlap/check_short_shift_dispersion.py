#!/usr/bin/env python3
"""Replay the short-shift dispersion certificate for Erdős #36 using integers."""

import json
import sys
from functools import lru_cache
from itertools import combinations, pairwise, permutations, product
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_four_shift_condition import exchanged
from check_plateau_exchanges import correlate_heights, derivative, moves, pairs, require

# Preferred short sign relative to the sign of H(n), right endpoints and weights.
TABLE = (
    (1, ((2, 5, (2, 2, 5)), (1, 1, (3, 1, 1)))),
    (-1, ((3, 10, (10, 1, 18)), (2, 5, (4, 0, 5)), (1, 1, (2, 0, 1)))),
)
SITES = ((0, 0), (1, 0), (0, 1), (0, -1), (-1, 0))
PATTERNS = tuple(product(range(1, 6), product((0, 1), repeat=5)))
CASES = tuple(product((1, -1), (1, -1), (1, 2)))


def events(w, a, index, sign, long):
    """At the central site return the contact, reverse contact and inward slope."""
    j = sign * (-index if long else index)
    forward = int((j % 5 < w) == (sign > 0))
    backward = int((-j % 5 < w) == (sign < 0))
    red = a[0]
    return (
        red * (1 - a[j]) * forward,
        red * (1 - a[-j]) * backward,
        (1 - 2 * red) * ((1 - a[j]) * forward - a[-j] * backward),
    )


def columns(w, a, index):
    """Factors multiplying the inward sign in V_t, V_(L-t), G."""
    plus = abs(a[index] - a[0])
    minus = abs(a[-index] - a[0])
    small = plus * (index < w) + minus * (5 - index >= w)
    return small, plus + minus - small, 1


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


@lru_cache(None)
def population():
    """Use equality rows first. Each row stores (left side, right side)."""
    red = tuple(a[0] for w, a in PATTERNS)
    eq = [(tuple(2 * r - 1 for r in red), 0)]
    bounds = [(tuple(25 * r for r in red), 66)]
    for j in range(1, 5):
        eq.append((tuple(a[j] - a[0] for w, a in PATTERNS), 0))
    for j in (1, 2):
        eq.append((tuple(int(j >= w) + int(5 - j >= w) - 1 for w, a in PATTERNS), 0))
    seen = {}
    for i, j in permutations(range(5), 2):
        gap = sub(SITES[j], SITES[i])
        for x, y, crossed in product((0, 1), repeat=3):
            key = gap, x, y, crossed
            row = tuple(
                int(
                    a[i] == x and a[j] == y and (j >= w) - (i >= w) + (j < i) == crossed
                )
                for w, a in PATTERNS
            )
            if key in seen:
                eq.append((sub(row, seen[key]), 0))
            else:
                seen[key] = row
                if x == 1 and y == 0:
                    bounds.append((row, 1))
    return tuple(eq), tuple(bounds)


@lru_cache(None)
def problem(preferred, alignment, relative, index):
    """Reflect so the short shift is positive. Its residue index is 1 or 2."""
    eq, bounds = population()
    short, long, contacts = [], [], []
    for w, a in PATTERNS:
        hit, reverse, gain = events(w, a, index, 1, False)
        tail, _, other = events(w, a, 3 - index, relative, True)
        c = columns(w, a, index)
        short.append(tuple(gain * u for u in c))
        long.append(tuple(other * u for u in c))
        contacts.append((hit, tail, (hit - reverse) * (preferred != alignment)))
    hit, tail, loss = zip(*contacts, strict=True)
    eq += ((hit, 1), (tail, 1))
    if relative != alignment:
        # In the orientation opposite to H(n), L_G(ell) <= n - 4m.
        bounds += ((tuple(2 * row[2] - 1 for row in long), -8),)
    return eq, bounds, tuple(short), tuple(long), loss


def objective(short, long, loss, weights, p, q):
    """Integer numerator with denominator 16 q (weights[0]+weights[1])."""
    scale = weights[0] + weights[1]
    return tuple(
        16
        * (
            sum(
                w * (p * u + (q - p) * v) for w, u, v in zip(weights, x, y, strict=True)
            )
            - 3 * p * scale * d
        )
        for x, y, d in zip(short, long, loss, strict=True)
    )


def replay(preferred, case, weights, p, q, dual):
    eq, bounds, short, long, loss = problem(preferred, *case)
    rows = eq + bounds
    goal = objective(short, long, loss, weights, p, q)
    scale, multipliers = dual
    require(type(scale) is int and scale > 0, "invalid scale")
    budget = -scale * p * (weights[0] + weights[1])
    residual = [scale * x for x in goal]
    total = 0
    last = -1
    for i, y in multipliers:
        require(type(i) is int and last < i < len(rows), "invalid constraint index")
        require(type(y) is int and (i < len(eq) or y >= 0), "invalid multiplier")
        last = i
        row, rhs = rows[i]
        total += y * rhs
        for j, x in enumerate(row):
            residual[j] -= y * x
    require(max(residual) <= 0 and total < budget, "dual gap")


def checks():
    for preferred, intervals in TABLE:
        left = (3, 14)
        for p, q, weights in intervals:
            require(0 < p <= q and gcd(p, q) == 1, "endpoint")
            require(p * left[1] > q * left[0], "interval order")
            require(min(weights) >= 0 and weights[0] + weights[1] > 0, "weights")
            for a, b in (left, (p, q)):
                for case in CASES:
                    yield preferred, case, weights, a, b
            left = p, q
        require(left == (1, 1), "incomplete cover")


def test_words():
    """Compare the cyclic coding to direct signed counts and slopes on real words."""
    index_of = {pattern: i for i, pattern in enumerate(PATTERNS)}
    eq, bounds = population()
    count = 0
    for n in range(2, 6):
        length = 2 * n
        for cells in combinations(range(length), n):
            red = sum(1 << j for j in cells)
            blue = (1 << length) - 1 - red
            counts = {k: pairs(red, blue, k) for k in range(1 - length, length)}
            peak = max(counts.values())
            for t, r in product(range(1, n), range(n, length)):
                u, v = sorted((t, length - r))
                offsets = (0, u, v, length - v, length - u)
                index = 1 if t == u else 2
                records = []
                for x in range(length):
                    w = sum(x + z < length for z in offsets)
                    a = tuple((red >> ((x + z) % length)) & 1 for z in offsets)
                    records.append(index_of[w, a])
                for row, rhs in eq:
                    require(sum(row[i] for i in records) == rhs * peak, "identity")
                for row, rhs in bounds:
                    require(sum(row[i] for i in records) <= rhs * peak, "bound")
                for sign in (1, -1):
                    fixed, _, short, long, loss = problem(-1, 1, sign, index)
                    for (row, _), k, scores in zip(
                        fixed[-2:], (t, sign * r), (short, long), strict=True
                    ):
                        require(
                            sum(row[i] for i in records) == counts[k], "contact count"
                        )
                        slopes = [
                            derivative(red, blue, k, *moves(red, blue, d))
                            for d in (t, length - t)
                        ]
                        slopes.append(length - abs(k) - 3 * counts[k] - counts[-k])
                        require(
                            [sum(scores[i][j] for i in records) for j in range(3)]
                            == slopes,
                            "slope",
                        )
                    require(
                        sum(loss[i] for i in records) == counts[t] - counts[-t],
                        "imbalance",
                    )
                    count += 1
    return count


BASE = (
    "010111110011101010111110101111010110101100101111011011011111110"
    "110000011000000000100000010100001000110001101100101010100110000"
)
FLIPS = (3, 14, 15, 82, 109, 113)


def family(d, h):
    return [
        int(b) ^ int(i in FLIPS and j < h) for i, b in enumerate(BASE) for j in range(d)
    ]


def test_family():
    for d, h in ((40, 1), (1, 0)):
        a = family(d, h)
        length = len(a)
        require(length == 126 * d and sum(a) * 2 == length, "balance")
        raw = correlate_heights(a, 1)
        peak = 31 * d - 2 * h
        active = {i + 1 - length for i, z in enumerate(raw) if z == peak}
        if h:
            expected = {-d, d, d + h} | set(range(63 * d, 65 * d + 1))
            require(sum(x != y for x, y in pairwise(a)) == 62, "jump count")
        else:
            expected = {-1, 1, 63, 64, 65}
        require(max(raw) == peak and active == expected, "maximizing set")
        red = sum(x << i for i, x in enumerate(a))
        blue = (1 << length) - 1 - red
        require(
            length - d - 3 * peak - pairs(red, blue, -d) == d + 8 * h, "uniform slope"
        )
        require(derivative(red, blue, 64 * d, *moves(red, blue, d)) == d, "short slope")
        numerator = exchanged(a, 8, [(d, 1)])
        f = [v + 1 - 2 * x for v, x in zip(numerator, a, strict=True)]
        require(min(f) >= 0 and max(f) <= 8 and sum(f) == 4 * length, "feasibility")
        moved = correlate_heights(f, 8)
        require(
            max(moved) == moved[length - 1 + 3 * d] == 1897 * d + 36 * h, "new peak"
        )

    # These four residues represent the four intervals formed by 0,h,2h,d-h,d.
    a = family(4, 1)
    covered = set()
    for k in (-4, 4, 5, 252, 253, 255, 256, 257, 259, 260):
        for i, x in enumerate(a):
            if 0 <= i + k < len(a) and x and not a[i + k]:
                covered.update((i, i + k))
    require(len(covered) == len(a), "missing endpoint")


if __name__ == "__main__":
    data = json.loads((HERE / "short-shift-dispersion.json").read_text())
    for args, witness in zip(checks(), data, strict=True):
        replay(*args, witness)
    print("Checked", len(data), "integer duals on", len(PATTERNS), "patterns.")
    print("Direct count and slope checks on", test_words(), "signed pairs.")
    test_family()
    print("Checked both rays and all endpoint classes of the example family.")
