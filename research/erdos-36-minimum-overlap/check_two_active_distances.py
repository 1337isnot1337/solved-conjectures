#!/usr/bin/env python3
"""Exact seven-position certificates for two active distances in Erdős 36."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_plateau_exchanges import derivative, moves, pairs, require, verify_move

# Each pair (a,b) represents the offset a*p+b*q, with 0 < p <= q.
SITES = ((-1, -1), (0, -1), (-1, 0), (0, 0), (1, 0), (0, 1), (1, 1))
CENTER = 3
GRID = 256
SCALE = 10_000_000
PATTERNS = [
    (0,) * start + colors + (0,) * (7 - stop)
    for start in range(7)
    for stop in range(start + 1, 8)
    for colors in product((1, 2), repeat=stop - start)
]


def difference(left, right):
    return tuple(y - x for x, y in zip(left, right))


def indicator(indices, colors):
    return [int(all(pattern[i] == c for i, c in zip(indices, colors))) for pattern in PATTERNS]


@dataclass
class Constraint:
    values: list
    bound: int
    equality: bool


def constraints(anchor, sign):
    rows = []

    def add(values, bound=0, equality=True):
        if any(values):
            rows.append(Constraint(values, bound, equality))

    # Counts of a nonempty colored configuration are invariant under translation.
    for size in (1, 2, 3):
        representatives = {}
        for sites in combinations(range(7), size):
            shape = tuple(difference(SITES[sites[0]], SITES[i]) for i in sites)
            if shape not in representatives:
                representatives[shape] = sites
                continue
            for colors in product((1, 2), repeat=size):
                old = indicator(representatives[shape], colors)
                new = indicator(sites, colors)
                add([b - a for a, b in zip(old, new)])

    red = indicator([CENTER], [1])
    blue = indicator([CENTER], [2])
    add([a - b for a, b in zip(red, blue)])
    add([3 * a for a in red], 8, False)
    active = {SITES[anchor], SITES[6 if sign == 1 else 0]}
    represented = set()
    for i, x in enumerate(SITES):
        for j, y in enumerate(SITES):
            gap = difference(x, y)
            if i == j or gap in represented:
                continue
            represented.add(gap)
            add(indicator([i, j], [1, 2]), 1, gap in active)

    def missing(i, j):
        return [int(bool(pattern[i]) and not pattern[j]) for pattern in PATTERNS]

    p = missing(CENTER, 4)
    q = missing(CENTER, 5)
    for i, j in combinations(range(7), 2):
        a, b = difference(SITES[i], SITES[j])
        miss = missing(i, j)
        # Missing board mass is min(L, a*p+b*q). Gaps at most p+q
        # throughout 0 <= p/q <= 1 attain the linear expression.
        add([m - a * u - b * v for m, u, v in zip(miss, p, q)], 0, b <= 1 and a + b <= 2)
    return rows


def slopes(anchor, sign):
    def cut(pattern, index):
        return int(
            (pattern[CENTER] == 1 and pattern[index] == 2)
            or (pattern[CENTER] == 2 and pattern[6 - index] == 1)
        )

    def same(pattern, index):
        return int(
            (pattern[CENTER] == 1 and pattern[6 - index] == 1)
            or (pattern[CENTER] == 2 and pattern[index] == 2)
        )

    def response(target, distance):
        return [
            (same(pattern, target) - cut(pattern, target))
            * (cut(pattern, distance) + cut(pattern, 6 - distance))
            for pattern in PATTERNS
        ]

    other = 6 if sign == 1 else 0
    return [[response(target, step) for step in [anchor, 6]] for target in [anchor, other]]


def reject_noninteger(token):
    raise ValueError(f"certificate contains a non-integer number: {token}")


def replay():
    data = json.loads(
        (HERE / "two-active-distances.json").read_text(),
        parse_float=reject_noninteger,
        parse_constant=reject_noninteger,
    )
    cases = [(anchor, sign) for anchor in (4, 5) for sign in (-1, 1)]
    require([(c["anchor"], c["sign"]) for c in data] == cases, "four order and sign cases")
    require(len(PATTERNS) == 494, "number of local patterns")
    for case in data:
        anchor, sign = case["anchor"], case["sign"]
        rows = constraints(anchor, sign)
        (ku, kv), (lu, lv) = slopes(anchor, sign)
        previous = 0
        largest = None
        for low, high, blend, multipliers in case["intervals"]:
            require(
                low == previous and low < high <= GRID and 0 <= blend <= SCALE, "interval coverage"
            )
            previous = high
            residual = [
                blend * (low * a + (GRID - low) * b)
                + (SCALE - blend) * (high * c + (GRID - high) * d)
                for a, b, c, d in zip(ku, kv, lu, lv)
            ]
            bound = 0
            indices = [i for i, _ in multipliers]
            require(
                indices == sorted(set(indices)) and all(0 <= i < len(rows) for i in indices),
                "constraint indices",
            )
            for index, weight in multipliers:
                row = rows[index]
                require(row.equality or weight >= 0, "negative inequality multiplier")
                bound += GRID * weight * row.bound
                residual = [r - GRID * weight * v for r, v in zip(residual, row.values)]
            # The union of all translated boards has length <= 3L <= 16m.
            bound += 16 * max(0, max(residual))
            require(32 * bound < -GRID * SCALE, "strict simultaneous descent certificate")
            largest = bound if largest is None else max(largest, bound)
        require(previous == GRID, "last interval")
        print(
            f"anchor {anchor}, sign {sign:+d}: {len(case['intervals'])} intervals, "
            f"largest certified upper bound {largest}/{GRID * SCALE}"
        )


def verify_population(word, short, long, peak):
    """Direct cell counts check the constraints and response signs for this pair."""
    if short < 0:
        word, short, long = word[::-1], -short, -long
    u, v = short, abs(long)
    p, q = sorted((u, v - u))
    anchor, sign = (4 if u == p else 5), (1 if long > 0 else -1)
    offsets = [a * p + b * q for a, b in SITES]
    counts = Counter(
        tuple(2 - word[i + x] if 0 <= i + x < len(word) else 0 for x in offsets)
        for i in range(-v, len(word) + v)
    )
    require(set(counts) <= set(PATTERNS) | {(0,) * 7}, "ordered on-board block")
    used = [(i, counts[w]) for i, w in enumerate(PATTERNS) if counts[w]]

    def total(values):
        return sum(values[i] * count for i, count in used)

    for row in constraints(anchor, sign):
        value = total(row.values)
        require(
            value == peak * row.bound if row.equality else value <= peak * row.bound,
            "constraints on an observed population",
        )
    red = sum(a << i for i, a in enumerate(word))
    blue = ((1 << len(word)) - 1) ^ red
    for k, targets in zip((short, long), slopes(anchor, sign)):
        for s, values in zip((u, v), targets):
            require(
                total(values) == derivative(red, blue, k, *moves(red, blue, s)),
                "pattern formula and direct directional derivative",
            )


def small_profiles():
    checked = set()
    word_count = pair_count = 0
    for n in range(1, 6):
        length = 2 * n
        for chosen in combinations(range(length), n):
            word_count += 1
            red = sum(1 << i for i in chosen)
            blue = ((1 << length) - 1) ^ red
            shifts = range(1 - length, length)
            counts = [pairs(red, blue, k) for k in shifts]
            m = max(counts)
            active = [k for k, c in zip(shifts, counts) if c == m]
            for k, ell in combinations(active, 2):
                u, v = sorted((k, ell), key=abs)
                cols = [moves(red, blue, s) for s in (abs(u), abs(v))]
                (a, b), (c, d) = [[derivative(red, blue, t, *col) for col in cols] for t in (u, v)]
                require(
                    any(
                        32 * max(j * a + (GRID - j) * b, j * c + (GRID - j) * d) < -m * GRID
                        for j in range(GRID + 1)
                    ),
                    "pair on a balanced word",
                )
                pair_count += 1
                if abs(u) == abs(v):
                    continue
                gap = abs(v) - abs(u)
                shape = ((abs(u) > gap) - (abs(u) < gap), (u * v > 0) - (u * v < 0))
                if shape not in checked:
                    verify_population([(red >> i) & 1 for i in range(length)], u, v, m)
                    checked.add(shape)
    require(len(checked) == 6, "both signs and all three orders including coincident sites")
    print(f"{word_count} balanced words through ten cells, {pair_count} pairs of contacts")


def run_example(lengths, first, m, active):
    word = [first ^ (i % 2) for i, length in enumerate(lengths) for _ in range(length)]
    length = len(word)
    n = length // 2
    red = sum(1 << i for i, a in enumerate(word) if a)
    blue = ((1 << length) - 1) ^ red
    shifts = range(1 - length, length)
    old = [pairs(red, blue, k) for k in shifts]
    require(
        sum(word) == n and max(old) == m and [k for k, c in zip(shifts, old) if c == m] == active,
        "balance, peak and all contacts",
    )
    ends = [
        (i, i + k)
        for k in active
        for i in range(length)
        if 0 <= i + k < length and word[i] and not word[i + k]
    ]
    require(
        len({r for r, _ in ends}) == len({b for _, b in ends}) == n and 2 * m <= n,
        "both entire color classes occur as endpoints and pass the test",
    )
    return word, red, blue


def check_peak(word, red, m, steps, den, expected, lag):
    counts, _ = verify_move(red, len(word), m, steps, [1] * len(steps), den)
    high = max(counts)
    require(
        Fraction(high, den**2 * (len(word) // 2)) == expected
        and [k for k, c in zip(range(1 - len(word), len(word)), counts) if c == high] == [lag],
        "improved normalized peak and unique maximizing shift",
    )


def examples():
    word = list(map(int, "01110100"))
    red = sum(a << i for i, a in enumerate(word))
    blue = 255 ^ red
    require(
        pairs(red, blue, -1)
        == pairs(red, blue, 4)
        == max(pairs(red, blue, k) for k in range(-8, 9))
        == 2,
        "small example contacts",
    )
    matrix = [[derivative(red, blue, k, *moves(red, blue, s)) for s in (1, 4)] for k in (-1, 4)]
    require(matrix == [[-5, 2], [1, -4]], "two-contact slopes in the eight-cell example")

    word, red, _ = run_example(
        [2, 3069, 4095, 1023, 2042, 1025, 2047, 3069],
        1,
        4092,
        [*range(-4095, -4089), *range(2042, 2048), *range(4090, 4096)],
    )
    check_peak(word, red, 4092, (2044, 4092), 5, Fraction(17611, 40930), 1023)
    print("16,372 cells: all endpoints used, improved peak 17611/40930 at +1023")

    lengths = [513, 511, 128, 128, 128, 384, 128, 256, 128, 128, 128, 513, 255, 128, 640]
    word, red, blue = run_example(lengths, 0, 1023, [-513, -512, -511, 511, 512, 513, 1023, 1024])
    require(
        derivative(red, blue, 1024, *moves(red, blue, 512)) == 127
        and derivative(red, blue, -512, *moves(red, blue, 1024)) == 385,
        "slopes protecting the two individual bands",
    )
    long_step = [
        sum(word[j] - a for j in (i - 1024, i + 1024) if 0 <= j < len(word))
        for i, a in enumerate(word)
    ]
    require(
        sum(a * b for a, b in zip(long_step, long_step[512:])) == 128, "long-band quadratic term"
    )
    require(
        word[1153] == 1 and all(word[1153 + j] == 0 for j in (-1024, -1023, 1023, 1024)),
        "one red cell has two blue neighbors throughout the long band",
    )
    check_peak(word, red, 1023, (512, 1024), 5, Fraction(4713, 10240), -128)
    check_peak(word, red, 1023, (512,), 3, Fraction(939, 2048), 128)
    print(
        "4,096 cells: each band obstructs strict first-order descent on the other; "
        "mixing the bands lowers the peak to 4713/10240"
    )


if __name__ == "__main__":
    replay()
    small_profiles()
    examples()
