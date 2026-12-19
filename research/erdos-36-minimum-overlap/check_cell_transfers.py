#!/usr/bin/env python3
"""Exact checks for localized distance exchanges in Erdős's minimum-overlap problem."""

from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_end_depths import data, dilate, endpoint_counts, moved_peak
from check_plateau_exchanges import correlate_heights, require
from check_shift_distribution import direction


def eliminate(rows, variables):
    """Reduce the specified coefficient columns, including any attached right sides."""
    table = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for j in range(variables):
        top = len(pivots)
        index = next((i for i in range(top, len(table)) if table[i][j]), None)
        if index is None:
            continue
        table[top], table[index] = table[index], table[top]
        scale = table[top][j]
        table[top] = [x / scale for x in table[top]]
        for i, row in enumerate(table):
            if i != top and row[j]:
                factor = row[j]
                table[i] = [x - factor*y for x, y in zip(row, table[top])]
        pivots.append(j)
    return table, pivots


def columns(word):
    return [direction(word, s) for s in range(1, len(word))]


def expansions(cols, changes):
    rows = zip(*cols, *changes)
    table, pivots = eliminate(rows, len(cols))
    require(all(not any(row[len(cols):]) for row in table[len(pivots):]), "inconsistent change")
    answers = []
    for j in range(len(changes)):
        coeff = [Fraction(0)] * len(cols)
        for i, p in enumerate(pivots):
            coeff[p] = table[i][len(cols) + j]
        answers.append(coeff)
    return len(pivots), answers


def signatures(cols):
    length = len(cols[0])
    rows, pivots = eliminate(cols, length)
    free = [j for j in range(length) if j not in pivots]
    # The all-ones normal has a nonzero coordinate in the omitted free position.
    require(free and all(sum(col) == 0 for col in cols), "balance normal")
    normals = []
    for j in free[:-1]:
        z = [Fraction(0)] * length
        z[j] = 1
        for row, p in zip(rows, pivots):
            z[p] = -row[j]
        scale = lcm(*(v.denominator for v in z))
        normals.append([int(v*scale) for v in z])
    return [tuple(z[i] for z in normals) for i in range(length)]


def vector(length, entries):
    result = [0] * length
    for i, value in entries:
        result[i] = value
    return result


def gradients(word, contacts):
    length = len(word)
    return [[(1-word[i+k] if 0 <= i+k < length else 0) -
             (word[i-k] if 0 <= i-k < length else 0) for i in range(length)] for k in contacts]


def slopes(rows, v):
    return [sum(x*y for x, y in zip(row, v)) for row in rows]


def check_implementation(word, change, coeff, denominator, target, knots):
    n = len(word) // 2
    heights = [denominator*bit + delta for bit, delta in zip(word, change)]
    require(moved_peak(heights, denominator) == (target, knots), "all signed overlaps")
    weights = [Fraction(1, n) - c / denominator for c in coeff]
    require(min(weights) >= 0, "ordinary exchange coefficients")
    for i, colrow in enumerate(zip(*columns(word))):
        value = word[i] + sum(w*x for w, x in zip(weights, colrow))
        require(value == 1 - Fraction(heights[i], denominator), "exact complementary profile")


def inside_open_segment(point, a, b):
    a1, a2 = a
    b1, b2 = b
    x, y = point
    if a == b:
        return point == a
    return ((x-a1)*(b2-a2) == (y-a2)*(b1-a1) and
            (x-a1)*(x-b1) + (y-a2)*(y-b2) < 0)


def check_four_cells():
    word = list(map(int, "110011111000010000000111100000000111011111111001011100"))
    length = len(word)
    _, _, m, pos, neg = data(word)
    contacts = pos + [-k for k in neg]
    require(m == 13 and pos == [3, 4, 5, 6, 8, 9, 10, 11] and
            neg == [4, 5, 19, 21, 22, 23, 24], "54-cell contacts")
    require(endpoint_counts(word, contacts) == (27, 27), "54-cell endpoints")
    cols = columns(word)
    points = signatures(cols)
    require(len(points[0]) == 2, "rank 51")
    rows = gradients(word, contacts)
    allowed = []
    for i, bit in enumerate(word):
        others = [j for j in range(length) if word[j] != bit]
        for j, k in combinations(others, 2):
            require(not inside_open_segment(points[i], points[j], points[k]), "three changed cells")
        if bit:
            for j in others:
                if points[i] == points[j]:
                    allowed.append((i, j, max(row[j]-row[i] for row in rows)))
    require([(i, j) for i, j, _ in allowed] == [(0, 53), (1, 52), (5, 48)] and
            all(cost >= 0 for _, _, cost in allowed), "all accessible pairs")
    change = vector(length, [(6, -55998), (17, 18179), (18, 25210), (27, 12609)])
    require(max(slopes(rows, change)) == -12609 and
            all(row[j] <= row[6] for row in rows for j in (17, 18, 27)), "strict cover")
    rank, (coeff,) = expansions(cols, [change])
    require(rank == 51, "four-cell expansion")
    check_implementation(word, change, coeff, 1260900, Fraction(433, 900), [6, 8])
    print("54 cells: three accessible pairs, no admissible three-site support, strict four-site peak 433/900")


def check_small_support(word, rows):
    # A change on three cells has one source or one sink and a splitting fraction.
    # Each slope can change sign only at 0, 1/3, 1/2, 2/3 or 1.
    for i, bit in enumerate(word):
        others = [j for j in range(len(word)) if word[j] != bit]
        sign = 2*bit - 1
        for j in others:
            require(max(sign*(row[j]-row[i]) for row in rows) >= 0, "no strict pair")
        for j, k in combinations(others, 2):
            for p, q in ((1, 4), (2, 5), (3, 5), (3, 4)):
                require(any(sign*(p*row[j] + (q-p)*row[k] - q*row[i]) >= 0 for row in rows),
                        "no strictly descending change on three cells")


def check_subcell_identity():
    words = 0
    for n in range(1, 5):
        length = 2*n
        for red in combinations(range(length), n):
            word = [int(i in red) for i in range(length)]
            for d in (3, 4, 5):
                fine = dilate(word, d)
                table = [direction(fine, s) for s in range(len(fine) + 1)]
                for j in range(length):
                    diff = [y-x for x, y in zip(direction(word, j), direction(word, j+1))]
                    for t in range(1, (d+1)//2):
                        actual = [y-x for x, y in zip(table[d*j+t], table[d*(j+1)-t])]
                        expect = [z * (t <= h < d-t) for z in diff for h in range(d)]
                        require(actual == expect, "central part of each original cell")
            words += 1
    print(f"Subcell identity verified on every distance of {words} balanced words, on three grids")


def check_uniform():
    special = list(map(int, "0010011000111111110000"))
    tested = corrected = 0
    for length in (2, 4, 6, 8, 10, 12, 22):
        if length == 22:
            words = [special]
        else:
            words = ([int(i in red) for i in range(length)]
                     for red in combinations(range(length), length//2))
        for word in words:
            counts = correlate_heights(word, 1)
            peak = max(counts)
            act = [i+1-length for i, value in enumerate(counts) if value == peak]
            score = [length-abs(k)-3*peak-counts[length-1-k] for k in act]
            G = [1-2*x for x in word]
            require(slopes(gradients(word, act), G) == score, "uniform score")
            if max(score) > 0:
                continue
            s = length - 4*peak
            fix = s > 0 and s in act and -s in act
            W = direction(word, s) if fix else [0]*length
            corrected += fix
            den = 16*length
            D = 4*length*den**2
            heights = [D*a + 4*length*den*g + w for a, g, w in zip(word, G, W)]
            value, _ = moved_peak(heights, D)
            require((length//2) * value <= peak - Fraction(1, 2048*length**3), "uniform margin")
            if word == special:
                require([k for k, v in zip(act, score) if v == 0] == [-2, 2, 3] and
                        endpoint_counts(word, act) == (11, 11), "uniform control")
                den = 4
                D = 4*length*den**2
                heights = [D*a + 4*length*den*g + w for a, g, w in zip(word, G, W)]
                require(moved_peak(heights, D) == (Fraction(450257, 991232), [2]), "larger amplitude")
            tested += 1
    print(f"Uniform weak descent: {tested} words checked, {corrected} with a paired correction")


def check_areas(heights, denominator, resolution):
    """Compare the areas of the real overlap and the profile of native means."""
    fine = correlate_heights(heights, denominator)
    means = [sum(heights[i:i+resolution]) for i in range(0, len(heights), resolution)]
    coarse = correlate_heights(means, denominator*resolution)
    fine = [0, *fine, 0]
    coarse = [0, *coarse, 0]
    for k in range(len(coarse)-1):
        start = k*resolution
        area = sum(fine[j] + fine[j+1] for j in range(start, start+resolution))
        require(area == coarse[k] + coarse[k+1], "native unit interval area")


def check_three_cells():
    word = list(map(int, "1111101000010000001010001111111100"))
    length = len(word)
    _, _, m, pos, neg = data(word)
    require(m == 8 and pos == [3, 4, 5, 6, 8] and neg == [8, 10, 11, 12, 13, 15],
            "34-cell contacts")
    contacts = pos + [-k for k in neg]
    require(endpoint_counts(word, contacts) == (17, 17), "34-cell endpoints")
    rows = gradients(word, contacts)
    check_small_support(word, rows)
    u = vector(length, [(2, -5), (14, 3), (22, 2)])
    v = vector(length, [(2, -2), (10, 1), (13, 1)])
    strict = vector(length, [(2, -1), (27, -1), (14, 1), (32, 1)])
    mean = [x+y for x, y in zip(u, v)]
    rank, (bu, bv) = expansions(columns(word), [u, v])
    require(rank == 33 and max(slopes(rows, strict)) == -1, "strict four-cell move")
    require(slopes(rows, u) == [-5, -2, -2, -5, -5, 0, -1, -3, -1, -1, -1], "native slopes")
    check_implementation(word, u, bu, 50, Fraction(9997, 21250), [-8])

    def at_eight(z):
        return sum(x*y for x, y in zip(z, z[8:]))

    require([at_eight(z) for z in (u, v, mean)] == [6, -2, -1] and
            slopes(rows, mean)[contacts.index(-8)] == 0, "same-mean native obstruction")
    d = 4
    fine = dilate(word, d)
    split = [z for x, y in zip(u, v) for z in (2*x, 2*y, 2*y, 2*x)]
    require([sum(split[i:i+d]) for i in range(0, len(split), d)] == [d*x for x in mean],
            "exact parent cell means")
    coeff = [Fraction(0)] * (d*length)
    for j, b in enumerate(bu, 1):
        coeff[d*j] += 2*b
    tail = Fraction(0)
    for j in range(length-1, 0, -1):
        tail += 2 * (bv[j-1]-bu[j-1])
        coeff[d*j-1] += tail
        coeff[d*(j-1)+1] -= tail
    old = correlate_heights(fine, 1)
    fine_contacts = [i+1-len(fine) for i, value in enumerate(old) if value == d*m]
    fine_slopes = slopes(gradients(fine, fine_contacts), split)
    require(max(fine_slopes) == 0 and
            [k for k, value in zip(fine_contacts, fine_slopes) if value == 0] == [-32],
            "all old real plateaus on the quarter grid")
    require(sum(x*y for x, y in zip(split, split[32:])) == 32, "strict quadratic decrease")
    check_areas([1200*b + x for b, x in zip(fine, split)], 1200, d)
    check_implementation(fine, split, coeff[1:], 1200, Fraction(1439999, 3060000), [-32])
    print("34 cells: finite descent needs three cells, strict first-order descent needs four")
    print("Same cell means: native shift -8 rises, quarter-cell exchange lowers the peak to 1439999/3060000")


if __name__ == "__main__":
    check_uniform()
    check_subcell_identity()
    check_four_cells()
    check_three_cells()
