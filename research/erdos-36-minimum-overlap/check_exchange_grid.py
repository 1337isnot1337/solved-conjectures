#!/usr/bin/env python3
"""Exact replay for uniform approximation by grid-distance exchanges."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_exchange_range import WORD, correlation, direction
from check_plateau_exchanges import correlate_heights, require


def subdivide(values, factor):
    return [value for value in values for _ in range(factor)]


def block_sums(values, stride):
    return [sum(values[i:i+stride]) for i in range(0, len(values), stride)]


def check_board(a, subdivisions=6):
    """Use all sixth-cell distances, then project onto three coarser grids."""
    length = len(a)
    fine = subdivide(a, subdivisions)
    vectors = [direction(fine, j) for j in range(len(fine)+1)]
    edges = [sum(x != y for x, y in zip(a, a[j:])) for j in range(length+1)]
    incidence = []
    for j, v in enumerate(vectors):
        count = edges[j // subdivisions] + edges[(j + subdivisions - 1) // subdivisions]
        edge_sum = sum(abs(v[i]) + abs(v[i+subdivisions-1])
                       for i in range(0, len(v), subdivisions))
        require(edge_sum == 2*count and (count > 0) == any(v), "one-sided edge identity")
        incidence.append(count)

    # Take a positive mixture and increase its amplitude until a box bound binds.
    weights = [1 + (j*length + j*j) % 5 for j in range(len(vectors))]
    move = [sum(w*v for w, v in zip(weights, column)) for column in zip(*vectors)]
    den = max(map(abs, move))
    heights = [den*x + z for x, z in zip(fine, move)]
    require(den > 0 and min(heights) >= 0 and max(heights) <= den, "saturated mixture")
    require(sum(w*c for w, c in zip(weights, incidence)) <= length*den, "edge budget")

    for q in [1, 2, 3]:
        stride = subdivisions // q
        grid = subdivide(a, q)
        grid_moves = [direction(grid, j) for j in range(len(grid)+1)]
        for j, v in enumerate(vectors):
            lower, remainder = divmod(j, stride)
            upper = min(lower + 1, len(grid))
            rounded = [(stride-remainder)*x + remainder*y
                       for x, y in zip(grid_moves[lower], grid_moves[upper])]
            require(rounded == block_sums(v, stride), "barycentric rounding")
        means = block_sums(heights, stride)
        grid_den = stride*den
        error = [stride*x - y for x, y in zip(heights, subdivide(means, stride))]
        l1 = Fraction(sum(map(abs, error)), subdivisions*grid_den)
        energy = Fraction(sum(x*x for x in error), subdivisions*grid_den**2)
        require(2*energy <= l1 <= Fraction(length, q), "uniform projection error")
        old_counts = correlate_heights(heights, den)
        new_counts = correlate_heights(means, grid_den)
        for k in range(1-len(means), len(means)):
            old = Fraction(old_counts[k*stride+len(fine)-1], subdivisions*den**2)
            new = Fraction(new_counts[k+len(means)-1], q*grid_den**2)
            quadratic = Fraction(correlation(error, error, k*stride), subdivisions*grid_den**2)
            require(new - old == quadratic <= energy, "aligned signed shift")


def forty_cell_example():
    a = list(map(int, WORD))
    fine = subdivide(a, 3)
    old = [36*x for x in fine]
    for j, w in [(3, 2), (11, 1), (94, 3)]:
        old = [x + w*v for x, v in zip(old, direction(fine, j))]
    grid = [108*x for x in a]
    for j, w in [(1, 6), (3, 1), (4, 2), (31, 6), (32, 3)]:
        grid = [x + w*v for x, v in zip(grid, direction(a, j))]
    require(grid == block_sums(old, 3), "exact integer-distance projection")
    old_counts = correlate_heights(old, 36)
    counts = correlate_heights(grid, 108)
    old_peak = Fraction(max(old_counts), 20*3*36**2)
    peak = Fraction(max(counts), 20*108**2)
    require(old_peak == Fraction(1555, 3888) < Fraction(2, 5)
            < peak == Fraction(46661, 116640), "loss of strictness on the native grid")
    require([i+1-len(a) for i, value in enumerate(counts) if value == max(counts)] == [14],
            "projected maximum")


def sharp_aligned_error():
    for length, q in [(4, 2), (8, 3), (20, 4)]:
        a = subdivide([i % 2 for i in range(length)], 2*q)
        moved = [x+v for x, v in zip(a, direction(a, 1))]
        require(set(moved) == {0, 1}, "half-fine-cell exchange is binary")
        grid = block_sums(moved, 2)
        require(grid.count(1) == 2*(length-1), "half-filled fine cells")
        at_zero = Fraction(sum(x*(2-x) for x in grid), 2*q*length)
        require(at_zero == Fraction(length-1, length*q), "sharp aligned-shift loss")


if __name__ == "__main__":
    checked = 0
    for length in range(2, 9, 2):
        for ones in combinations(range(length), length//2):
            positions = set(ones)
            check_board([int(i in positions) for i in range(length)])
            checked += 1
    require(checked == 98, "small-board count")
    forty_cell_example()
    sharp_aligned_error()
    print("Verified 98 complete sixth-cell direction sets and their three coarser projections.")
    print("Verified loss of strictness on rounding the 40-cell witness to integer distances.")
