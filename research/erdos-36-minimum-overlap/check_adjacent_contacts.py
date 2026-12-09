#!/usr/bin/env python3
"""Exact checks for distance exchanges at adjacent Erdős 36 contacts."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_cell_transfers import check_implementation, columns, expansions, gradients, slopes
from check_end_depths import data, dilate, endpoint_counts, moved_peak
from check_plateau_exchanges import correlate_heights, require
from check_shift_distribution import direction


def dot(row, values):
    return sum(x*y for x, y in zip(row, values))


def odd_column(word, j):
    length = len(word)
    out = []
    for i, bit in enumerate(word):
        forward = word[i+j] - bit if i+j < length else 0
        backward = word[i-j] - bit if i >= j else 0
        out.append(forward - backward)
    return out


def midpoint_row(word, k):
    def color(i, red):
        if 0 <= i < len(word):
            return word[i] if red else 1-word[i]
        return 0

    return [color(i+k+1, False) - color(i+k, False) +
            color(i-k-1, True) - color(i-k, True) for i in range(len(word))]


def check_formulas(word):
    length = len(word)
    n = length // 2
    resolution = 6
    half = resolution // 2
    fine = dilate(word, resolution)
    double = dilate(word, 2)
    odd = [odd_column(word, j) for j in range(length+1)]
    for j in range(length):
        endpoints = [x+y for x, y in zip(direction(fine, resolution*j),
                                          direction(fine, resolution*(j+1)))]
        for cut in range(1, half+1):
            left = direction(fine, resolution*j+cut)
            right = direction(fine, resolution*(j+1)-cut)
            for i in range(len(fine)):
                cell, phase = divmod(i, resolution)
                mask = int(phase >= resolution-cut) - int(phase < cut)
                require(left[i]+right[i]-endpoints[i] ==
                        mask*(odd[j+1][cell]-odd[j][cell]), "odd distance masks")

    p = [sum(1-bit for bit in word[i+1:]) if a else sum(word[:i])
         for i, a in enumerate(word)]
    q = [n-y for y in p]
    total = [sum(col) for col in zip(*odd)]
    require(total == [x-y for x, y in zip(q, p)], "signed incidence count")
    overlaps = [0, *correlate_heights(word, 1), 0]
    peak = max(overlaps)
    # Test the projection on an arbitrary fine shape, separately from the
    # tent formula on a two-piece shape. Neither identity needs feasibility.
    shape = [((i+3)*(r+2) + 3*i*i-r*r) % 13 - 6
             for i in range(length) for r in range(resolution)]
    half_sums = [sum(shape[i:i+half]) for i in range(0, len(fine), half)]
    v = [2*(i % 3)-bit for i, bit in enumerate(word)]
    u = [bit-1-i % 5 for i, bit in enumerate(word)]
    tent = [z for x, y in zip(v, u) for z in [x-y]*half + [x+y]*half]
    native_slopes = slopes(gradients(word, range(-length, length+1)), v)
    for k in range(-length, length):
        row = midpoint_row(word, k)
        a, b = overlaps[length+k:length+k+2]
        j = k if k >= 0 else -k-1
        if k >= 0:
            require(dot(row, p) == j*b-(j+1)*a, "positive incidence formula")
            h = 1-word[j]+word[-1-j]
            outward_opposite = overlaps[length-j-1] - overlaps[length-j]
        else:
            require(-dot(row, q) == j*a-(j+1)*b, "negative incidence formula")
            h = word[j]+1-word[-1-j]
            outward_opposite = overlaps[length+j+1] - overlaps[length+j]
        if a == b == peak:
            require(h == 1+outward_opposite and dot(row, total) == 2*peak-n*h,
                    "opposite count at a maximizing edge")
        fine_rows = gradients(fine, range(resolution*k, resolution*k+resolution))
        for t, actual in enumerate(slopes(fine_rows, tent)):
            lhs, rhs = native_slopes[length+k:length+k+2]
            require(actual == (resolution-t)*lhs+t*rhs+min(t,resolution-t)*dot(row, u),
                    "half-step first variation at every fine knot")
        prefix = [shape[i*resolution:(i+1)*resolution] for i in range(length)]
        for t in range(1, resolution):
            imbalance = [sum(pieces[resolution-t:]) - sum(pieces[:t]) for pieces in prefix]
            reflected = dot(fine_rows[t], shape) + dot(fine_rows[resolution-t], shape)
            means = [sum(pieces) for pieces in prefix]
            native = sum(slopes(gradients(word, [k, k+1]), means))
            require(reflected == native + dot(row, imbalance), "reflected first variations")
        for t in (0, half):
            half_row, = gradients(double, [2*k+t//half])
            require(dot(fine_rows[t], shape) == dot(half_row, half_sums),
                    "projection of all fine directions at half-integer shifts")


def autocorrelation(vector, k):
    return dot(vector, vector[abs(k):])


def check_example():
    word = list(map(int, "1111101000010000001010001111111100"))
    length = len(word)
    red = {0, 1, 11, 24, 26, 27}
    blue = {8, 14, 15, 16, 17, 21}
    require(all(word[i] for i in red) and all(not word[i] for i in blue), "colors moved")
    d = [int(i in red or i in blue) for i in range(length)]
    v = [(1-2*a)*x for a, x in zip(word, d)]
    _, _, m, positive, negative = data(word)
    contacts = positive+[-k for k in negative]
    require((m, positive, negative) == (8, [3,4,5,6,8], [8,10,11,12,13,15]) and
            endpoint_counts(word, contacts) == (17,17), "peak and endpoint test")
    spin = [1-2*a for a in word]
    strict = [x*(1+int(i in (6,8,18,30))+2*int(i == 15)) for i, x in enumerate(spin)]
    require(slopes(gradients(word, [3]), spin) == [1] and
            slopes(gradients(word, contacts), strict) == [0,0,0,0,-5,-5,-7,-10,-10,-13,-14],
            "strictly inward one-sign example beyond the uniform test")
    native_rank, _ = expansions(columns(word), [v, strict])
    odd_rank, _ = expansions([odd_column(word, j) for j in range(1, length)], [d])
    require(native_rank == odd_rank == length-1, "native and odd ranks")
    require(slopes(gradients(word, contacts), v) == [0,0,0,0,-1,-1,-6,-4,-6,-4,-4],
            "first variation of the prescribed cell means")
    block = range(3, 7)
    require([autocorrelation(v, k) for k in block] == [-1,0,-1,0], "symmetric area obstruction")
    require([dot(midpoint_row(word, k), d) for k in range(3, 6)] == [2,2,2],
            "three strictly decreasing midpoint slopes")

    for e in (1, 2, 3, 5, 8):
        expanded = dilate(word, e)
        means = dilate(v, e)
        magnitudes = dilate(d, e)
        split = [z for x, y in zip(means, magnitudes) for z in (x+y,x-y)]
        require([split[i]+split[i+1] for i in range(0,len(split),2)] == [2*x for x in means],
                "prescribed means on every expanded unit cell")
        fine = dilate(expanded, 2)
        old = correlate_heights(fine, 1)
        act = [i+1-len(fine) for i, value in enumerate(old) if value == 2*e*m]
        changes = slopes(gradients(fine, act), split)
        zeros = [k for k, change in zip(act, changes) if change == 0]
        require(max(changes) == 0 and zeros == list(range(6*e, 12*e+1, 2)),
                "all old maximizing half-grid knots")
        require(all(autocorrelation(split, k) > 0 for k in zeros), "positive aligned curvature")
        require(all(autocorrelation(means,k)+autocorrelation(means,k+1) < 0
                    for k in range(3*e,6*e)), "symmetric obstruction on every expanded unit interval")
        if e == 1:
            require([autocorrelation(split, k) for k in zeros] == [8,4,4,8],
                    "twice the four native autocorrelations")
            at_eighth = [8*a+x for a,x in zip(fine,split)]
            require(moved_peak(at_eighth, 8) == (Fraction(15,32), [7,8,10]),
                    "full finite peak at one eighth")
            rank, (beta,) = expansions(columns(fine), [split])
            require(rank == 66, "half-grid rank")
            check_implementation(fine, split, beta, 32768, Fraction(252645135,536870912), [8,10])
            require(Fraction(8,17)-Fraction(252645135,536870912) == Fraction(1,9126805504),
                    "ordinary exchange deficit")


if __name__ == "__main__":
    count = 0
    for n in range(1,5):
        for red_cells in combinations(range(2*n), n):
            check_formulas([int(i in red_cells) for i in range(2*n)])
            count += 1
    print(f"Odd distance masks, half-cell projection and signed incidence identities on {count} words")
    check_example()
    print("Four consecutive zero-slope knots, three symmetric area obstructions, normalized peak 15/32")
    print("Ordinary half-grid exchanges lower the peak by 1/9126805504; unit-cell dilations 1, 2, 3, 5, 8 checked")
