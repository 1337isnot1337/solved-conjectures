#!/usr/bin/env python3
"""Exact dual replay for simultaneous descent at three arbitrary signed shifts."""

import json
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_four_shift_condition import exchanged
from check_plateau_exchanges import correlate_heights, require
from check_two_active_distances import PATTERNS, constraints

SCALE = 10**7
NEAR = 1024
EXCEPTION = (1, 1, -1), (1, 1, 2, 0)
SITES = ((0, 0, -1), (0, -1, 0), (-1, 0, 0), (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))


def determinant(a, b, c):
    return sum(
        a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3])
        for i in range(3)
    )


def vertices():
    planes = [(*w, -1) for w in product((-1, 0, 1), repeat=3)]
    planes.extend(tuple(int(j == i) for j in range(4)) for i in range(4))
    out = set()
    for rows in combinations(planes, 3):
        v = [
            (-1) ** i * determinant(*(row[:i] + row[i + 1 :] for row in rows))
            for i in range(4)
        ]
        if sum(v[:3]) < 0:
            v = [-x for x in v]
        mass = sum(v[:3])
        if not mass or min(v[:3]) < 0 or abs(v[3]) > mass:
            continue
        d = gcd(*v)
        out.add(tuple(x // d for x in v))
    return sorted(out)


def gap(i, j):
    return tuple(b - a for a, b in zip(SITES[i], SITES[j]))


def short(d):
    return sum(map(abs, d)) == 1 or min(d) < 0 < max(d)


def possible(w, case):
    start = next(i for i, x in enumerate(w) if x)
    end = 6 - next(i for i, x in enumerate(reversed(w)) if x)
    if start and end < 6 and short(gap(start - 1, end + 1)):
        return False
    if case == "wide":
        return not (w[0] and w[6])
    return case == "free" or bool(w[0] or w[6])


def primary(pats, signs):
    """Rows are (integer coefficients, upper bound times NEAR, equality)."""
    rows = []

    def add(v, b=0, equal=True):
        v = list(v)
        if any(v):
            rows.append((v, b, equal))

    def letters(s, colors):
        return [int(all(w[i] == c for i, c in zip(s, colors))) for w in pats]

    def missing(i, j):
        return [int(bool(w[i]) and not w[j]) for w in pats]

    add(int(w[3] == 1) - int(w[3] == 2) for w in pats)
    add((25 * int(w[3] == 1) for w in pats), 66 * NEAR, False)
    for size in range(1, 5):
        reps = {}
        for sites in combinations(range(7), size):
            key = tuple(gap(sites[0], i) for i in sites)
            if key not in reps:
                reps[key] = sites
                continue
            for colors in product((1, 2), repeat=size):
                add(
                    x - y
                    for x, y in zip(letters(sites, colors), letters(reps[key], colors))
                )
    distances = [missing(3, j) for j in (4, 5, 6)]
    for i, j in combinations(range(7), 2):
        d = gap(i, j)
        length = [sum(u * v for u, v in zip(d, x)) for x in zip(*distances)]
        for a, b in ((i, j), (j, i)):
            add((x - y for x, y in zip(missing(a, b), length)), 0, short(d))
            add(letters((a, b), (1, 2)), NEAR, False)
        if not short(d):
            for k, u in enumerate(d):
                if u > 0:
                    add((x - y for x, y in zip(distances[k], missing(i, j))), 0, False)
    for j, s in enumerate(signs, 1):
        add((-x for x in letters((3, 3 + j * s), (1, 2))), 1 - NEAR, False)
    return rows


def pad(row, left, right):
    v, b, e = row
    return [0] * left + v + [0] * right, b, e


@lru_cache(None)
def model(signs, case):
    base = [w for w in PATTERNS if possible(w, case)]
    # Each auxiliary block compares one shorter distance with r.
    blocks = {
        "free": (),
        "wide": (),
        "upper": ((1, 5),),
        "lower": ((2, 4),),
        "split": ((1, 4), (2, 5)),
    }[case]
    indices = [i for i, w in enumerate(PATTERNS) if w[0] or w[6]]
    width = len(indices)
    size = len(base) + len(blocks) * width
    rows = [pad(row, 0, size - len(base)) for row in primary(base, signs)]
    for j, (index, anchor) in enumerate(blocks):
        offset = len(base) + j * width
        for row in constraints(anchor, 1):
            # The old checker imposes equalities at its two exact contacts.
            # Only universal upper bounds are used in the auxiliary blocks.
            v = [row.values[i] for i in indices]
            item = (v, NEAR * row.bound, row.equality and row.bound == 0)
            rows.append(pad(item, offset, size - offset - width))
        shared = {}
        for start, pats, sites, coef in [
            (0, base, (0, 3 - index, 3, 3 + index, 6), 1),
            (offset, [PATTERNS[i] for i in indices], (0, 6 - anchor, 3, anchor, 6), -1),
        ]:
            for i, w in enumerate(pats):
                key = tuple(w[k] for k in sites)
                if any(key):
                    if key not in shared:
                        shared[key] = [0] * size
                    shared[key][start + i] = coef
        rows.extend((shared[key], 0, True) for key in sorted(shared))
    return base, rows, size, 1 + len(blocks)


def cost(word, signs, v):
    if not word[3]:
        return 0
    # Red is 1, blue is 2. Charge positive weighted gain above the mass price.
    color = 1 if word[3] == 1 else -1
    gain = v[3]
    for i, s in enumerate(signs, 1):
        gain += v[i - 1] * (int(word[3 + i * s] == 2) - int(word[3 - i * s] == 1))
    return max(0, color * gain)


def cases():
    vs = vertices()
    for z in product((1, -1), repeat=2):
        signs = (1, *z)
        for v in vs:
            tags = (
                ("wide", "upper", "lower", "split")
                if (signs, v) == EXCEPTION
                else ("free",)
            )
            for tag in tags:
                yield signs, v, tag


def replay(signs, v, case, proof):
    pats, rows, size, blocks = model(signs, case)
    residual = [-SCALE * cost(w, signs, v) for w in pats] + [0] * (size - len(pats))
    bound = 0
    for index, y in proof:
        require(
            type(index) is int and 0 <= index < len(rows) and type(y) is int,
            "integer dual",
        )
        vector, rhs, equal = rows[index]
        require(equal or y <= 0, "wrong inequality sign")
        bound += y * rhs
        for i, c in enumerate(vector):
            residual[i] += y * c
    bound -= NEAR * 16 * blocks * max(0, max(residual))
    result = Fraction(bound, SCALE * NEAR * sum(v[:3]))
    require(result > Fraction(1, 200), f"insufficient margin for {signs}, {v}, {case}")
    return result


def check_family():
    root = [int(c) for c in "01111101110000100000001011001000111111"]
    length = len(root)
    require(length == 38 and sum(root) == 19, "balance of the base word")
    base = correlate_heights(root, 1)
    require(
        max(base) == 9
        and [i for i, v in enumerate(base, 1 - length) if v == 9] == [-7, -5, 9],
        "base peaks",
    )
    pairs = [
        (i, i + k)
        for i in range(length)
        for k in (-7, -5, 9)
        if 0 <= i + k < length and root[i] and not root[i + k]
    ]
    require([len(set(c)) for c in zip(*pairs)] == [19, 18], "endpoint counts")
    # The first L-1 entries of the L-1 exchange columns have full rank mod 2.
    basis = {}
    for s in range(1, length):
        v = exchanged(root, 2, [(s, 1)])
        key = sum((x % 2) << i for i, x in enumerate(v[:-1]))
        while key:
            i = key.bit_length()
            if i not in basis:
                basis[i] = key
                break
            key ^= basis[i]
    require(len(basis) == length - 1, "base exchange span")
    for d, h in [(1, 0), (3, 1)]:
        word = [
            x for a, b in zip(root, reversed(root)) for x in [b] * h + [a] * (d - h)
        ]
        require(2 * sum(word) == len(word), "expanded balance")
        for den, profile, peak, shifts in [
            (1, word, 9 * d - h, [-7, -5, 9] if not h else [-21, -15, 26, 27]),
            (
                3,
                exchanged(word, 3, [(d, 1)]),
                77 * d - 6 * h,
                [-7, -6] if not h else [-21],
            ),
        ]:
            values = correlate_heights(profile, den)
            require(
                max(values) == peak
                and [k for k, v in enumerate(values, 1 - len(word)) if v == peak]
                == shifts,
                "family knots",
            )
    print("Checked both rays of the interleaved family and the base exchange span.")


def main():
    check_family()
    cert = json.loads((HERE / "three-signed-shifts.json").read_text())
    jobs = list(cases())
    require(len(jobs) == len(cert) == 563, "incomplete vertex cover")
    bounds = [replay(*job, proof) for job, proof in zip(jobs, cert)]
    print("Checked", len(vertices()), "vertices and", len(bounds), "dual certificates.")
    print(
        "Smallest proved gain per peak unit",
        min(bounds),
        "at",
        jobs[bounds.index(min(bounds))],
    )


if __name__ == "__main__":
    main()
