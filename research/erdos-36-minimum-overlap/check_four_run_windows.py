"""Exact local checks for four-run-windows.md. Python 3.12, standard library."""

import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_clustered_shifts import (
    Case,
    allowance,
    case_profile,
    convolve,
    correction,
    correlate_heights,
    end_residual,
    require,
    smoothing_kernel,
    stencils,
    subdivide,
)

ENDS = (("111", "000"), ("110", "000"), ("110", "001"))
MOVES = ((194, (31, 17, 33, 7), 3, 1), (301, (37, 34, 52, 1), 5, -1))
MASKS = [
    m
    for m in product((0, 1), repeat=10)
    if all(sum(m[i : i + 5]) < 5 for i in range(6))
]
EXPECTED = {
    194: (
        (14078, 14052),
        ((15060, 16294), (15044, 16024), (14448, 15214)),
        13968,
        (2378, 8337, 9704),
    ),
    301: (
        (31190, 30204),
        ((31112, 29420), (31060, 30082), (28592, 28540)),
        36120,
        (714, 12188, 12173),
    ),
}


def make_move(data, ends):
    d, short, t, _ = data
    left, right = ends
    copies = sum(x != y for x, y in zip(left, right[::-1], strict=True))
    long = 6 * t // copies
    require(2 * sum(short) + long <= d, "box")
    return Case(left, right, 2, d, (*short, 0, 0), (0, 0, 0, 0, 0, long))


def loss(row, mask):
    return sum(w * (1 - v) for w, v in zip(row, mask, strict=True))


def grouped(move, side, phase):
    # Read the two ends inwards in the colors for this sign.
    a, b = [subdivide([int(v) for v in word], 2) for word in (move.left, move.right)]
    if side < 0:
        a, b = [1 - v for v in a], [1 - v for v in b]

    def edge(x, y):
        coeff = convolve(smoothing_kernel(move), end_residual(x, y, move))
        out = [0] * 10
        for j, t in enumerate(coeff, -12):
            if t:
                index = (j + phase) // 2 + 4
                require(0 <= index < 10, "edge range")
                out[index] += t
        return out

    left = edge(a, b)
    right = edge([1 - v for v in b], [1 - v for v in a])
    require(
        sum(max(0, x) for x in left + right) == allowance(move, phase)[int(side < 0)],
        "grouped",
    )
    return left, right


def cluster(mask, i, side):
    # A contact at slot i ... i+3, then test the extra contacts.
    if mask[i : i + 4] != (1,) * 4:
        return False
    left = i >= 2 and mask[i - 2]
    right = i + 5 < len(mask) and mask[i + 5]
    if side < 0:
        return left or right
    return (
        (left and i >= 3 and mask[i - 3])
        or (right and i + 6 < len(mask) and mask[i + 6])
        or (left and right)
    )


def check_gaps(gaps, side):
    if side < 0:
        return min(gaps[:3]) >= 1
    return any(
        all(x >= y for x, y in zip(gaps, goal, strict=True))
        for goal in ((0, 1, 2, 2), (3, 3, 2, 1))
    )


def windows(move, side, phase, row):
    left, right = grouped(move, side, phase)
    limit = allowance(move, phase)[int(side < 0)]
    # At fixed increment -1, 0 or 1, maximize the correction over its possible bits.
    # Index 9 is unconstrained because there is no next knot.
    price = []
    for a, b in zip(left[:9], right[:9], strict=True):
        cap = max(a, 0) + max(b, 0)
        price.append((cap - a - b, cap - max(a, b), cap))
    masks = assignments = 0
    for mask in MASKS:
        slack = limit - loss(row, mask)
        if slack < 0:
            continue
        masks += 1
        starts = [
            i
            for i in range(1, 6)
            if cluster(mask, i, side) and min(row[i - 1], row[i + 4]) > slack
        ]
        require(starts, ("contacts and flanking deficits", mask, slack))
        sums = [0] * 10

        def visit(j, remaining, sums=sums, mask=mask, starts=starts):
            nonlocal assignments
            if j == 9:
                assignments += 1
                smallest = min(y for y, b in zip(sums, mask, strict=True) if b)
                require(
                    any(
                        check_gaps([v - smallest for v in sums[i : i + 4]], side)
                        for i in starts
                    ),
                    ("gaps", mask, sums, side),
                )
                return
            for delta, cost in enumerate(price[j], -1):
                if cost <= remaining:
                    sums[j + 1] = sums[j] + delta
                    visit(j + 1, remaining - cost)

        visit(0, slack)
    return masks, assignments


def near_zero(move, rows):
    size = 38
    lags = range(-9, 9)
    word = list(map(int, move.left + "0" * (size - 6) + move.right[::-1]))
    base = correction(word, move, lags)
    maximum = base.copy()
    for i in range(3, size - 3):
        word[i] = 1
        step = correction(word, move, lags)
        word[i] = 0
        for idx, (u, v) in enumerate(zip(step, base, strict=True)):
            if 10 <= i < size - 10:
                require(u == v, "unexpected interior coefficient")
            maximum[idx] += max(0, u - v)
    margins = []
    for q, cap in zip(lags, maximum, strict=True):
        k, phase = divmod(abs(q), 2)
        signed = [(k + i - 4) * (1 if q >= 0 else -1) for i in range(10)]
        forced = [6 if j == 0 else (-j if j in (-1, -2) else 0) for j in signed]
        lower = min(
            sum(
                w * max(y, 1 - v)
                for w, y, v in zip(rows[phase], forced, mask, strict=True)
            )
            for mask in MASKS
        )
        margins.append(lower - cap)
    return min(margins)


def check_all():
    for data in MOVES:
        d, _, _, side = data
        losses, positive, negative, boundary = EXPECTED[d]
        for h, ends in enumerate(ENDS):
            move = make_move(data, ends)
            rows = []
            totals = []
            for phase, full in enumerate(stencils(move)):
                row = full[2:12]
                require(min(row) >= 0 and sum(row) == 2 * d * d, "weights")
                require(min(loss(row, z) for z in MASKS) == losses[phase], "loss")
                limits = allowance(move, phase)
                require(limits == (positive[h][phase], negative), "allowance")
                require(limits[int(side > 0)] < losses[phase], "safe sign")
                totals.append(windows(move, side, phase, row))
                rows.append(row)
            margin = near_zero(move, rows)
            require(margin == boundary[h] > 0, "small lags")
            print(d, ends, totals, "boundary", margin)


def examples():
    # Reuse the earlier control without duplicating the word.
    path = Path(__file__).with_name("five-consecutive-shifts.md")
    words = [
        s
        for s in path.read_text().splitlines()
        if len(s) == 118 and set(s) == {"0", "1"}
    ]
    require(len(words) == 1, "118-cell reference")
    a = list(map(int, words[0]))
    for step, margin in enumerate((254, 885)):
        if step:
            a[28], a[46] = a[46], a[28]
        size = len(a)
        original = correlate_heights(a, 1)
        contacts = [i - size + 1 for i, t in enumerate(original) if t == 29]
        require(
            max(original) == 29
            and sum(a) == 59
            and a[:3] == [1] * 3
            and a[-3:] == [0] * 3,
            "sample",
        )
        require(all(y - x > 4 for x, y in zip(contacts, contacts[4:])), "five knots")
        if step:
            require(
                contacts
                == [-52, -51, -50, -48, -47, -46, -45, 6, 10, 11, 16, 17, 18, 19, 21],
                "variant",
            )
            require(
                len(
                    {
                        h
                        for i, v in enumerate(a)
                        if v
                        for k in contacts
                        if 0 <= i + k < size and not a[i + k]
                        for h in (i, i + k)
                    }
                )
                == size,
                "coverage",
            )
        move = make_move(MOVES[0], ENDS[0])
        heights = case_profile(a, move)
        counts = correlate_heights(heights, move.denominator)
        require(29 * 2 * 194**2 - max(counts) == margin, "peak")
        require(
            [i - 2 * size + 1 for i, y in enumerate(counts) if y == max(counts)]
            == [-95],
            "lag",
        )
        print("118 cells, swap", step, "drop numerator", margin)


if __name__ == "__main__":
    check_all()
    examples()
