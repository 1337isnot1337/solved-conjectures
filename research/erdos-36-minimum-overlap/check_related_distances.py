#!/usr/bin/env python3
"""Integer replay for three related maximizing distances in the Erdős overlap problem."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys
import json
import struct

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_plateau_exchanges import derivative, moves, pairs, require, verify_move
from check_two_active_distances import run_example

GRID = 4096
SCALE = 10_000_000
NEAR = 1024
MARGIN = 256
BITS = 64
BIAS = 1 << (BITS - 1)


def gap(x, y):
    return (y[0] - x[0], y[1] - x[1])


def mark(events):
    """Pack one zero or one per pattern in base 2^64."""
    flags = bytes(events)
    table = bytearray(8 * len(flags))
    table[::8] = flags
    return int.from_bytes(table, "little")


@dataclass(frozen=True)
class Row:
    packed: int
    bound: int  # Right side in units of 1/NEAR.
    equality: bool
    height: int  # Absolute bound on a single pattern coefficient.


class Stencil:
    def __init__(self, chamber, sign_q, sign_sum):
        # Coordinate (i,j) is the physical offset i*p+j*q.
        require(chamber in (0, 1) and sign_q in (-1, 1) and sign_sum in (-1, 1), "case")
        ratio = (1, 3) if chamber == 0 else (3, 4)
        ends = ((0, 1), (1, 2)) if chamber == 0 else ((1, 2), (1, 1))
        self.sites = sorted(
            product((-1, 0, 1), repeat=2), key=lambda x: ratio[0] * x[0] + ratio[1] * x[1]
        )

        def short(a, b):
            return all((a - 1) * num + (b - 1) * den <= 0 for num, den in ends)

        pats = []
        for start in range(9):
            for stop in range(start + 1, 10):
                if start > 0 and stop < 9 and short(*gap(self.sites[start - 1], self.sites[stop])):
                    continue
                pats.extend(
                    (0,) * start + colors + (0,) * (9 - stop)
                    for colors in product((1, 2), repeat=stop - start)
                )
        self.patterns = pats
        self.one = mark(1 for _ in pats)
        letters = [[mark(w[i] == color for w in pats) for color in range(3)] for i in range(9)]

        def event(indices, colors):
            result = self.one
            for i, c in zip(indices, colors):
                result &= letters[i][c]
            return result

        rows = []
        seen = set()

        def add(packed, bound=0, equality=True, height=1):
            if equality and bound == 0 and packed < 0:
                packed = -packed
            key = (packed, bound, equality)
            if key not in seen and packed:
                seen.add(key)
                rows.append(Row(packed, bound, equality, height))

        for size in (1, 2, 3, 4):
            representatives = {}
            for sites in combinations(range(9), size):
                shape = tuple(gap(self.sites[sites[0]], self.sites[i]) for i in sites)
                if shape not in representatives:
                    representatives[shape] = sites
                    continue
                for colors in product((1, 2), repeat=size):
                    add(event(sites, colors) - event(representatives[shape], colors))

        pos = self.sites.index
        center = pos((0, 0))
        red, blue = letters[center][1:]
        add(red - blue)
        add(25 * red, 66 * NEAR, False, 25)
        targets = [(1, 0), (0, sign_q), (sign_sum, sign_sum)]
        represented = set()
        for i, x in enumerate(self.sites):
            for j, y in enumerate(self.sites):
                d = gap(x, y)
                if i == j or d in represented:
                    continue
                represented.add(d)
                pair = event((i, j), (1, 2))
                add(pair, NEAR, False)
                if d in targets:
                    add(-pair, 1 - NEAR, False)

        def missing(i, j):
            return (letters[i][1] | letters[i][2]) & letters[j][0]

        p = missing(center, pos((1, 0)))
        q = missing(center, pos((0, 1)))
        for i, j in combinations(range(9), 2):
            a, b = gap(self.sites[i], self.sites[j])
            add(missing(i, j) - a * p - b * q, 0, short(a, b), 1 + abs(a) + abs(b))
        self.rows = rows

        def cut(d):
            i = pos(d)
            other = pos((-d[0], -d[1]))
            return red & letters[i][2] | blue & letters[other][1]

        def same(d):
            i = pos(d)
            other = pos((-d[0], -d[1]))
            return red & letters[other][1] | blue & letters[i][2]

        states = []
        for d in targets:
            bad, good = cut(d), same(d)
            states.append(
                (bad & (self.one ^ good), self.one ^ (bad ^ good), good & (self.one ^ bad))
            )
        steps = [(1, 0), (0, 1), (1, 1)]
        self.groups = []
        for signs in product((-1, 0, 1), repeat=3):
            subset = self.one
            for choices, sgn in zip(states, signs):
                subset &= choices[sgn + 1]
            if subset:
                counts = [(subset & cut(d)) + (subset & cut((-d[0], -d[1]))) for d in steps]
                self.groups.append((signs, counts))

    def upper_responses(self, vertices):
        values = [0, 0, 0]
        for signs, counts in self.groups:
            cap = max(sum(v * g for v, g in zip(vertex, signs)) for vertex in vertices)
            for i, count in enumerate(counts):
                values[i] += cap * count
        return values

    def largest(self, packed):
        data = (packed + BIAS * self.one).to_bytes(8 * len(self.patterns), "little")
        return max(v for (v,) in struct.iter_unpack("<Q", data)) - BIAS


ROOT = ((GRID, 0, 0), (0, GRID, 0), (0, 0, GRID))


def children(vertices):
    a, b, c = vertices

    def middle(x, y):
        sums = [i + j for i, j in zip(x, y)]
        require(all(v % 2 == 0 for v in sums), "simplex grid exhausted")
        return tuple(v // 2 for v in sums)

    ab, bc, ac = middle(a, b), middle(b, c), middle(a, c)
    return ((a, ab, ac), (ab, b, bc), (ac, bc, c), (ab, bc, ac))


def bound(stencil, vertices, weights, multipliers):
    require(
        len(weights) == 3
        and all(type(w) is int and w >= 0 for w in weights)
        and sum(weights) == SCALE,
        "distance weights",
    )
    residual = sum(w * c for w, c in zip(weights, stencil.upper_responses(vertices)))
    norm = 2 * GRID * SCALE
    right = 0
    previous = -1
    for index, h in multipliers:
        require(
            type(index) is int and type(h) is int and previous < index < len(stencil.rows),
            "constraint index or coefficient",
        )
        previous = index
        row = stencil.rows[index]
        require(row.equality or h >= 0, "negative inequality multiplier")
        residual -= GRID * h * row.packed
        right += GRID * h * row.bound
        norm += GRID * abs(h) * row.height
    require(norm < BIAS, "packed coefficients can carry")
    return right + 16 * NEAR * max(0, stencil.largest(residual))


def replay():
    def leaf_tree(st, vertices, node, depth):
        require(isinstance(node, list), "tree node")
        if len(node) == 2:
            weights, multipliers = node
            cap = bound(st, vertices, weights, multipliers)
            require(MARGIN * cap < -GRID * NEAR * SCALE, "insufficient strict margin")
            return 1, depth, cap
        require(len(node) == 4, "all four subtriangles required")
        results = [
            leaf_tree(st, tri, subtree, depth + 1) for tri, subtree in zip(children(vertices), node)
        ]
        return sum(r[0] for r in results), max(r[1] for r in results), max(r[2] for r in results)

    import lzma

    with lzma.open(
        HERE / "related-distance-certificates.json.xz", "rt", encoding="utf-8"
    ) as stream:
        data = json.load(stream)
    cases = list(product((0, 1), (-1, 1), (-1, 1)))
    require([tuple(case["parameters"]) for case in data] == cases, "eight order and sign cases")
    total = 0
    for case in data:
        st = Stencil(*case["parameters"])
        count, depth, cap = leaf_tree(st, ROOT, case["tree"], 0)
        total += count
        print(
            f"{case['parameters']}: {len(st.patterns)} patterns, {count} triangles, "
            f"depth {depth}, bound {cap}/{GRID * NEAR * SCALE}"
        )
    print(f"{total} terminal triangles checked")


def check_intersection(rows, m):
    # Barycentric coordinates (x,y,1-x-y); each tuple is a*x+b*y <= c.
    lines = [(-1, 0, 0), (0, -1, 0), (1, 1, 1)]
    lines.extend((MARGIN * (a - c), MARGIN * (b - c), -m - MARGIN * c) for a, b, c in rows)
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        den = a * e - b * d
        if not den:
            continue
        x, y = c * e - b * f, a * f - c * d
        if den < 0:
            x, y, den = -x, -y, -den
        if all(i * x + j * y <= h * den for i, j, h in lines):
            return
    raise ValueError("no common weight at the certified margin")


def observed(word, targets, m, chamber):
    if targets[0] < 0:
        word = word[::-1]
        targets = tuple(-k for k in targets)
    p, q, v = map(abs, targets)
    sq, sv = (1 if k > 0 else -1 for k in targets[1:])
    st = Stencil(chamber, sq, sv)
    counts = Counter()
    for i in range(-v, len(word) + v):
        sites = [i + a * p + b * q for a, b in st.sites]
        pattern = tuple(2 - word[j] if 0 <= j < len(word) else 0 for j in sites)
        if any(pattern):
            counts[pattern] += 1
    index = {w: i for i, w in enumerate(st.patterns)}
    require(counts.keys() <= index.keys(), "actual board patterns")
    used = [(BITS * index[w], count) for w, count in counts.items()]

    def total(packed):
        packed += BIAS * st.one
        return sum((((packed >> shift) % (1 << BITS)) - BIAS) * count for shift, count in used)

    require(sum(counts.values()) <= 16 * m, "actual population mass")
    for row in st.rows:
        actual = NEAR * total(row.packed)
        require(
            actual == m * row.bound if row.equality else actual <= m * row.bound,
            "constraint on actual word",
        )
    red = sum(a << i for i, a in enumerate(word))
    blue = ((1 << len(word)) - 1) ^ red
    for k, corner in zip(targets, ROOT):
        for d, f in zip((p, q, v), st.upper_responses((corner,))):
            require(
                total(f) == GRID * derivative(red, blue, k, *moves(red, blue, d)),
                "observed signed variation",
            )


def small_profiles():
    words = systems = 0
    seen = set()
    for n in range(1, 7):
        for chosen in combinations(range(2 * n), n):
            words += 1
            red = sum(1 << i for i in chosen)
            blue = ((1 << (2 * n)) - 1) ^ red
            shifts = range(1 - 2 * n, 2 * n)
            c = [pairs(red, blue, k) for k in shifts]
            m = max(c)
            K = [k for k, h in zip(shifts, c) if h == m]
            mags = sorted(set(map(abs, K)))
            for p, q in combinations_with_replacement(mags, 2):
                v = p + q
                if v not in mags:
                    continue
                marks = [k for k in K if abs(k) in (p, q, v)]
                rows = [
                    [derivative(red, blue, k, *moves(red, blue, d)) for d in (p, q, v)]
                    for k in marks
                ]
                check_intersection(rows, m)
                systems += 1
                for ks in product(*[[k for k in marks if abs(k) == s] for s in (p, q, v)]):
                    for chamber in (0, 1) if q == 2 * p else (int(q < 2 * p),):
                        key = (
                            chamber,
                            (q > 2 * p) - (q < 2 * p),
                            p == q,
                            ks[0] * ks[1] > 0,
                            ks[0] * ks[2] > 0,
                        )
                        if key not in seen:
                            observed([(red >> i) & 1 for i in range(2 * n)], ks, m, chamber)
                            seen.add(key)
    require(
        {(a, d, e) for a, _, _, d, e in seen} == set(product((0, 1), (False, True), (False, True)))
        and any(c for _, _, c, _, _ in seen)
        and any(b == 0 for _, b, _, _, _ in seen),
        "order/sign cases and both coincident spacings",
    )
    print(f"{words} balanced words through twelve cells, {systems} contact systems")


def examples():
    word = "0000100100111010111111110101100111000000"
    red = sum((c == "1") << i for i, c in enumerate(word))
    blue = ((1 << len(word)) - 1) ^ red
    K = (-1, 2, 3)
    m = max(pairs(red, blue, k) for k in range(-len(word), len(word) + 1))
    require(all(pairs(red, blue, k) == m == 8 for k in K), "three contacts on the 40-cell word")
    B = [[derivative(red, blue, k, *moves(red, blue, d)) for d in (1, 2, 3)] for k in K]
    require(B == [[-16, 0, 0], [0, -16, 0], [0, 0, -16]], "three distances needed among this menu")

    lengths = [8192, 4096, 4097, 6143, 2048, 12289, 2047, 2048, 4096, 2048, 6144]
    active = [-16385, -16384, -4097, -4096, 4096, 4097, 12288, 12289]
    word, red, _ = run_example(lengths, 0, 12288, active)
    steps = (4096, 12288, 16384)
    radius = max(min(abs(abs(k) - s) for s in steps) for k in active)
    require(radius == 1 and NEAR * len(lengths) * radius < 12288, "three-band radius")
    counts, _ = verify_move(red, len(word), 12288, steps, (2, 1, 1), 10)
    m = max(counts)
    require(
        Fraction(m, 100 * (len(word) // 2)) == Fraction(236747, 532480)
        and [k for k, c in zip(range(1 - len(word), len(word)), counts) if c == m] == [-2048],
        "whole peak on the worked word",
    )
    print("53,248 cells: every cell is a maximizing endpoint, peak 236747/532480 at -2048")


if __name__ == "__main__":
    replay()
    small_profiles()
    examples()
