#!/usr/bin/env python3
"""Exact distance-exchange checks for the 40-cell minimum-overlap example."""

from itertools import combinations, groupby
from pathlib import Path
import sys

# Isolated Python omits the script directory from the import path.
sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_plateau_exchanges import derivative, moves, pairs, require, verify_move


WORD = "0000100100111010111111110101100111000000"


def contacts(word):
    length = len(word)
    red = sum((ch == "1") << i for i, ch in enumerate(word))
    blue = ((1 << length) - 1) ^ red
    counts = {k: pairs(red, blue, k) for k in range(1 - length, length)}
    peak = max(counts.values())
    active = [k for k, value in counts.items() if value == peak]
    return red, blue, peak, active


def response_matrix(red, blue, active, length):
    ends = [moves(red, blue, s) for s in range(length)]
    return [[derivative(red, blue, k, *at_s) for at_s in ends] for k in active]


def certify_sparse_obstructions(rows, active, length):
    # A mask contains exactly the distances with nonnegative weighted slope.
    def nonnegative_mask(col_values):
        return sum(1 << s for s, value in enumerate(col_values) if value >= 0)

    row_at = dict(zip(active, rows))
    extra = [2 * x + 2 * y + 3 * z for x, y, z in
             zip(row_at[-17], row_at[-16], row_at[6])]
    masks = [nonnegative_mask(row) for row in [*rows, extra]]

    def cover(selected):
        signature = sum(1 << s for s in selected)
        require(any(signature & mask == signature for mask in masks),
                f"missing nonnegative row or weighted row on {selected}")

    active_magnitudes = sorted(set(map(abs, active)))
    for size, distances in [(3, range(1, length)), (5, active_magnitudes)]:
        for selected in combinations(distances, size):
            cover(selected)
    # The two end intervals have just one nonzero projected distance each.
    # A repeated interval is contained in a pair of distinct intervals.
    for i, j in combinations(range(1, length - 1), 2):
        cover(sorted({i, i + 1, j, j + 1}))
    print("Blocked 9,139 integer triples, 4,368 active-magnitude five-sets,"
          " and 703 pairs of real-distance intervals.")


def check_single_exchange(active):
    # Half-cell coordinates give the values of B and Q at the endpoints of
    # each interval of exchange distances on which both are affine.
    word = [int(ch) for ch in WORD for _ in range(2)]
    blue = [1 - x for x in word]
    length = len(word)

    def corr(x, y, k):
        return sum(x[i] * y[i+k] for i in range(max(0, -k), min(length, length-k)))

    ends = []
    for s in range(length + 1):
        v = [sum(word[j] - word[i] for j in (i-s, i+s) if 0 <= j < length)
             for i in range(length)]
        ends.append([(corr(v, blue, 2*k) - corr(word, v, 2*k), corr(v, v, 2*k))
                     for k in active])
    for left, right in zip(ends, ends[1:]):
        for distance_half in (0, 1):
            for amplitude_half in (0, 1):
                def covers(k):
                    b0, q0 = left[k]
                    b1, q1 = right[k]
                    for t in (distance_half, distance_half + 1):
                        b = (2-t)*b0 + t*b1
                        q = (2-t)*q0 + t*q1
                        if any(2*b - u*q < 0 for u in (amplitude_half, amplitude_half + 1)):
                            return False
                    return True
                require(any(covers(k) for k in range(len(active))),
                        "an amplitude-distance rectangle is unprotected")
    print("All 320 rectangles exclude a single real distance at every feasible amplitude.")


def check_boundary_convexity():
    checked = 0
    for length in range(6, 19, 2):
        # Exchanging the color names makes the end strips blue.
        board = (1 << length) - 1
        for places in combinations(range(1, length - 1), length // 2):
            red = sum(1 << i for i in places)
            blue = board ^ red
            counts = {k: pairs(red, blue, k) for k in range(-length, length + 1)}
            peak = max(counts.values())
            active = [k for k, value in counts.items() if value == peak]
            runs = [[k for _, k in group] for _, group in
                    groupby(enumerate(active), key=lambda p: p[1] - p[0])]
            width = max(map(len, runs))
            h = (width + 1) // 2
            if width < 3 or min(active) * max(active) >= 0:
                continue
            if places[0] < h or length - 1 - places[-1] < h:
                continue
            mass = {k: pairs(red, board, k) for k in counts}
            if any(mass[k-1] + mass[k+1] < 2 * mass[k] for run in runs for k in run[1:-1]):
                continue
            for k in active:
                slopes = []
                for s in range(1, h + 1):
                    slope = derivative(red, blue, k, *moves(red, blue, s))
                    def second(values):
                        return values.get(k-s, 0) + values.get(k+s, 0) - 2*values[k]
                    require(slope == 2*second(counts) - second(mass), "boundary identity")
                    slopes.append(slope)
                require(next((v for v in slopes if v), 0) < 0, "first nonzero slope")
            checked += 1
    require(checked == 77, "boundary-convex tied plateau count")
    print("Verified the boundary identity and strict descent on 77 blue-ended words through 18 cells.")


def check_witnesses():
    red, blue, peak, active = contacts(WORD)
    require(peak == 8 and len(active) == 28 and set(range(1, 9)) <= set(active),
            "source plateau")
    red_ends = blue_ends = 0
    for k in active:
        red_ends |= red & (blue >> k if k > 0 else blue << -k)
        blue_ends |= blue & (red << k if k > 0 else red >> -k)
    require(red_ends.bit_count() == blue_ends.bit_count() == 20, "endpoint sets")
    rows = response_matrix(red, blue, active, len(WORD))
    stress = {-10: 2, -9: 2, 2: 1, 5: 1, 6: 1, 7: 1, 8: 1}
    row_at = dict(zip(active, rows))
    weighted = [sum(w * row_at[k][s] for k, w in stress.items())
                for s in range(len(WORD))]
    require(sum(w * weighted[abs(k)] for k, w in stress.items()) == 6
            and weighted[2] == -17, "reusing the same weights")
    for refinement, coeff, den, expected_peak, expected_lags, largest_slope in [
            (1, {1: 1, 2: 1, 3: 1, 4: 1, 5: 2, 6: 1}, 16, 2022, [-4], -1),
            (1, {1: 6, 3: 1, 30: 3, 34: 2}, 30, 7191, [5], -1),
            (3, {3: 2, 11: 1, 94: 3}, 36, 31100, [42], -1),
            (1, {2: 2, 3: 1}, 8, 509, [-14, 8, 14], 5)]:
        word = "".join(ch * refinement for ch in WORD)
        r, b, m, ks = contacts(word)
        mat = response_matrix(r, b, ks, len(word))
        require(max(sum(c * row[s] for s, c in coeff.items()) for row in mat) == largest_slope,
                "largest active first variation")
        counts, heights = verify_move(r, len(word), m, list(coeff), list(coeff.values()), den)
        direct = [sum(heights[i] * (den - heights[i+k])
                      for i in range(max(0, -k), min(len(word), len(word)-k)))
                  for k in range(1-len(word), len(word))]
        require(counts == direct and max(counts) == expected_peak, "direct full peak")
        require([i + 1 - len(word) for i, c in enumerate(counts) if c == max(counts)]
                == expected_lags, "final maximizing lags")
    v = [sum(c*(int(WORD[j]) - int(WORD[i])) for s, c in ((2, 2), (3, 1))
             for j in (i-s, i+s) if 0 <= j < len(WORD)) for i in range(len(WORD))]
    require(2*row_at[6][2] + row_at[6][3] == 5
            and sum(x*y for x, y in zip(v, v[6:])) == 56, "initial uphill direction")
    check_single_exchange(active)
    certify_sparse_obstructions(rows, active, len(WORD))


if __name__ == "__main__":
    check_witnesses()
    check_boundary_convexity()
