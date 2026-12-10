#!/usr/bin/env python3
"""Exact stencil and boundary certificates for clustered maximizing shifts in Erdős 36."""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_four_shift_condition import (
    Case,
    case_profile,
    convolve,
    end_residual,
    exchanged,
    smoothing_kernel,
    subdivide,
)
from check_plateau_exchanges import correlate_heights, require


@dataclass(frozen=True)
class Certificate:
    move: Case
    positive: tuple
    negative: tuple


DENSITY = ((8, 5),)
FOUR = ((5, 4),)
SPARSE_FOUR = (*FOUR, (6, 4))
CASES = [
    Certificate(Case(left, right, 1, den, short, long), DENSITY, DENSITY)
    for left, right, den, short, long in [
        ("00", "00", 5, (1, 1), (0, 0)),
        ("01", "01", 5, (1, 1), (0, 0)),
        ("01", "10", 19, (4, 4), (1, 0)),
        ("00", "01", 17, (3, 4), (0, 1)),
        ("00", "10", 13, (2, 3), (0, 1)),
        ("111", "000", 20, (3, 4, 1), (0, 0, 1)),
        ("110", "000", 13, (2, 1, 2), (0, 0, 1)),
        ("110", "001", 8, (1, 1, 1), (0, 0, 1)),
    ]
]
CASES.extend(
    [
        Certificate(Case("11", "00", 1, 21, (4, 4), (0, 1)), SPARSE_FOUR, FOUR),
        Certificate(Case("11", "00", 2, 49, (6, 5, 8, 2), (0, 0, 0, 3)), FOUR, SPARSE_FOUR),
    ]
)


def stencils(move):
    d = move.resolution
    radius = len(move.left)
    K = smoothing_kernel(move)
    W = convolve(K, K)
    rows = []
    for phase in range(d):
        row = [0] * (4 * radius + 2)
        for j, w in enumerate(W, -2 * radius * d):
            q, r = divmod(j + phase, d)
            row[2 * radius + q] += (d - r) * w
            if r:
                row[2 * radius + q + 1] += r * w
        require(sum(row) == d * move.denominator**2, "stencil mass")
        rows.append(row)
    return rows


def allowance(move, phase):
    d = move.resolution
    R = len(move.left)
    left = subdivide(list(map(int, move.left)), d)
    right = subdivide(list(map(int, move.right)), d)

    def part(x, y):
        bins = {}
        for i, c in enumerate(
            convolve(smoothing_kernel(move), end_residual(x, y, move)), -2 * R * d
        ):
            j = (i + phase) // d
            bins[j] = bins.get(j, 0) + c
        return sum(max(0, c) for c in bins.values())

    left_blue = [1 - x for x in left]
    right_blue = [1 - x for x in right]
    return part(left, right) + part(right_blue, left_blue), part(right, left) + part(
        left_blue, right_blue
    )


def deficiency(cert, row, side, index, length, peak_floor):
    """Minimize the integer loss given the two signed contact rules and pair capacities."""
    R = len(cert.move.left)
    knots = [index + j for j in range(-2 * R, 2 * R + 2)]
    forced = [max(0, peak_floor - (max(0, length - abs(k)) if k else 0)) for k in knots]
    base = sum(max(1, f) * w for f, w in zip(forced, row))
    memory = max(w for rules in (cert.positive, cert.negative) for w, _ in rules) - 1
    history_mask = (1 << memory) - 1

    @lru_cache(None)
    def largest_saved(i, history):
        if i == len(row):
            return 0
        k = knots[i]
        if k == 0:
            return largest_saved(i + 1, 0)
        shifted = (history << 1) & history_mask
        best = largest_saved(i + 1, shifted)
        rules = cert.positive if side * k > 0 else cert.negative
        if not forced[i] and all(
            (history & ((1 << (w - 1)) - 1)).bit_count() < cap for w, cap in rules
        ):
            best = max(best, row[i] + largest_saved(i + 1, shifted | 1))
        return best

    return base - largest_saved(0, 0)


def correction(word, move, lags):
    old = correlate_heights(subdivide(word, move.resolution), 1)
    new = correlate_heights(case_profile(word, move), move.denominator)
    W = convolve(smoothing_kernel(move), smoothing_kernel(move))
    rad = len(W) // 2
    size = len(word) * move.resolution

    def at(k):
        return old[size - 1 + k] if abs(k) < size else 0

    return [new[size - 1 + k] - sum(w * at(k + j - rad) for j, w in enumerate(W)) for k in lags]


def boundary(cert, rows, length, peak_floor):
    move = cert.move
    R, d = len(move.left), move.resolution
    size = length * d
    lags = [
        k
        for k in range(1 - size, size)
        if abs(k) < (2 * R + 1) * d or size - abs(k) < (2 * R + 1) * d
    ]
    word = list(map(int, move.left)) + [0] * (length - 2 * R) + list(map(int, move.right[::-1]))
    base = correction(word, move, lags)
    maxima = base.copy()
    coef = []
    for i in range(R, length - R):
        word[i] = 1
        delta = [x - y for x, y in zip(correction(word, move, lags), base)]
        word[i] = 0
        if 4 * R + 1 <= i < length - (4 * R + 1):
            require(not any(delta), "correction depends on a remote cell")
        maxima = [x + max(0, v) for x, v in zip(maxima, delta)]
        coef.append(delta)
    margins = []
    for j, k in enumerate(lags):
        witness = word.copy()
        for i, t in enumerate(coef, R):
            witness[i] = int(t[j] > 0)
        require(correction(witness, move, [k])[0] == maxima[j], "affine boundary maximum")
        index, phase = divmod(abs(k), d)
        loss = deficiency(cert, rows[phase], 1 if k >= 0 else -1, index, length, peak_floor)
        margins.append(loss - maxima[j])
    return min(margins)


def certify_tables():
    for cert in CASES:
        move = cert.move
        d, R = move.resolution, len(move.left)
        rows = stencils(move)
        large_length = max(22, 2 * (4 * R + 1))
        interior = []
        for phase, row in enumerate(rows):
            losses = [deficiency(cert, row, side, 16, 64, 1) for side in [1, -1]]
            errors = allowance(move, phase)
            interior.append((losses, errors))
        require(
            all(p > e for losses, errors in interior for p, e in zip(losses, errors)),
            "interior gap",
        )
        margins = [boundary(cert, rows, L, 5) for L in range(22, large_length, 2)]
        margins.append(boundary(cert, rows, large_length + 6, 5))
        require(min(margins) > 0, "boundary gap")
        print(
            move.left, move.right, d, move.denominator, interior, "edge", min(margins), flush=True
        )


def allows(knots, rules):
    return all(all(y - x >= width for x, y in zip(knots, knots[cap:])) for width, cap in rules)


def matches(word, case):
    return word.startswith(case.left) and word.endswith(case.right[::-1])


def test_move(word, cert, peak):
    move = cert.move
    moved = case_profile(list(map(int, word)), move)
    return (
        max(correlate_heights(moved, move.denominator))
        < peak * move.resolution * move.denominator**2
    )


def short_boards():
    checked = [0, 0, 0]
    census = 0
    for length in range(2, 21, 2):
        for red in combinations(range(length), length // 2):
            census += 1
            bits = sum(1 << i for i in red)
            blue = ((1 << length) - 1) ^ bits
            positive = [(bits & (blue >> k)).bit_count() for k in range(1, length)]
            negative = [(blue & (bits >> k)).bit_count() for k in range(1, length)]
            peak = max(max(positive), max(negative))
            P = [k for k, v in enumerate(positive, 1) if v == peak]
            N = [k for k, v in enumerate(negative, 1) if v == peak]
            binary = format(bits, f"0{length}b")[::-1]
            comp = binary.translate(str.maketrans("01", "10"))
            orientations = (binary, binary[::-1], comp, comp[::-1])
            if allows(P, DENSITY) and allows(N, DENSITY):
                if length <= 4:
                    moved = exchanged(list(map(int, binary)), 12, [(1, 4), (length - 1, 1)])
                    require(max(correlate_heights(moved, 12)) < peak * 144, "two or four cells")
                else:
                    selected = [
                        (w, c) for w in orientations for c in CASES[:-2] if matches(w, c.move)
                    ]
                    require(bool(selected), "orientation coverage")
                    require(test_move(*selected[0], peak), f"density on {binary}")
                checked[0] += 1
            for j, cert in enumerate(CASES[-2:], 1):
                if (
                    matches(binary, cert.move)
                    and allows(P, cert.positive)
                    and allows(N, cert.negative)
                ):
                    require(test_move(binary, cert, peak), f"signed windows on {binary}")
                    checked[j] += 1
    require(census == 250952 and checked == [248074, 17299, 17406], "short-board census")
    print(f"{census} balanced words inspected. Short checks {checked}.", flush=True)


def controls():
    def check(word, den, terms, peak_numerator, contacts):
        heights = exchanged(list(map(int, word)), den, terms)
        values = correlate_heights(heights, den)
        active = [
            k for k in range(1 - len(word), len(word)) if values[len(word) - 1 + k] == max(values)
        ]
        require(max(values) == peak_numerator and active == contacts, "example peak or signs")

    five = "001001110111110000"
    check(five, 1, [], 4, [-9, -6, -5, -2, 2, 3, 4, 5, 6])
    check(five, 5, [(1, 1), (2, 1)], 98, [5])
    dense = "110000100101000110111111101000"
    check(dense, 1, [], 7, [-16, -14, -13, -12, -11, -9, -8, -7, -6, 1, 2, 3, 4, 6, 7])
    check(dense, 7, [(1, 1), (2, 2), (29, 1)], 336, [-10])
    long = "1100000111110101000000000010100111111110111001101100"
    check(long, 1, [], 12, [-19, -16, -12, -11, -10, -9, -7, -6, -5, 5, 9, 10, 11, 12])
    check(long, 7, [(1, 1), (2, 2), (51, 1)], 588, [-9])
    check(long, 3, [(2, 1)], 107, [-9])
    for word in [five, dense, long]:
        L = len(word)
        counts = correlate_heights(list(map(int, word)), 1)
        contacts = [k for k in range(1 - L, L) if counts[L - 1 + k] == max(counts)]
        pairs = [
            (i, i + k)
            for k in contacts
            for i in range(L)
            if 0 <= i + k < L and word[i] == "1" and word[i + k] == "0"
        ]
        require(
            len({i for i, j in pairs}) == len({j for i, j in pairs}) == L // 2, "endpoint coverage"
        )
    print("Reproduced the five-shift and dense four-shift examples and the 52-cell control.")


if __name__ == "__main__":
    certify_tables()
    short_boards()
    controls()
