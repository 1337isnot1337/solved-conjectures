#!/usr/bin/env python3
"""Exact real-distance range certificates for the Erdős minimum-overlap problem."""

from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_exchange_distances import WORD, contacts
from check_plateau_exchanges import require, verify_move


def correlation(x, y, k):
    return sum(x[i] * y[i+k] for i in range(max(0, -k), min(len(x), len(x)-k)))


def direction(a, s):
    return [sum(a[j]-a[i] for j in (i-s, i+s) if 0 <= j < len(a)) for i in range(len(a))]


def curved_exchange():
    word = "001001111101011000"
    red, _, peak, active = contacts(word)
    a = list(map(int, word))
    b = [1 - y for y in a]
    require(peak == 4 and sum(a) == 9, "balanced 18-cell board")
    endpoint_pairs = [(i, i+k) for k in active for i in range(len(a))
                      if 0 <= i+k < len(a) and a[i] and b[i+k]]
    require(len({i for i, _ in endpoint_pairs}) == len({j for _, j in endpoint_pairs}) == 9,
            "all endpoints occur in maximizing pairs")
    v, w = direction(a, 2), direction(a, 1)
    rows = [(k, correlation(v, b, k) - correlation(a, v, k),
             correlation(w, b, k) - correlation(a, w, k), correlation(v, v, k))
            for k in active]
    require(rows == [(-5,-2,-1,-1), (-4,-2,-2,-1), (-2,-7,-1,-13), (-1,-1,-8,-1),
                     (1,0,-8,-1), (2,-7,0,-13), (3,0,1,2), (4,-2,-2,-1),
                     (8,-1,-3,1), (10,-6,-6,-8)], "second-order coefficients")
    counts, heights = verify_move(red, len(a), peak, [1, 2], [1, 8], 64)
    direct = [correlation(heights, [64-y for y in heights], k)
              for k in range(1-len(a), len(a))]
    require(counts == direct and max(counts) == 16221
            and [i+1-len(a) for i,value in enumerate(counts) if value == max(counts)] == [3],
            "curved exchange at epsilon = 1/8")
    require(F(max(counts), 9*64**2) == F(5407, 12288) < F(4, 9), "normalized peak")
    print("Verified second-order descent on the 18-cell partition.")


def quadratic_obstruction():
    # Each vertex of the line arrangement on [0,2]^2 has half-integral coordinates.
    a = [int(ch) for ch in WORD for _ in range(2)]
    b = [1-x for x in a]
    moves = [direction(a, s) for s in range(5)]
    stress = [(-2, 1), (5, 16)]
    require(all(correlation(a, b, 2*k) == 16 for k, _ in stress), "active stress knots")
    values = []
    for i, v in enumerate(moves):
        row = []
        for w in moves[:i+1]:
            def pair(k):
                return (correlation(v, b, k) - correlation(a, v, k)
                        + correlation(w, b, k) - correlation(a, w, k)
                        - correlation(v, w, k) - correlation(w, v, k))
            row.append(sum(weight * pair(2*k) for k, weight in stress))
        values.append(row)
    require(values == [[0], [0, 0], [0, 16, 32], [0, 0, 48, 64], [0, 32, 64, 32, 0]],
            "two-knot quadratic certificate")
    # The final red run has three cells, the following blue run has six.
    require(WORD.endswith("111000000"), "transfer budget at the last color boundary")
    word = "".join(ch*6 for ch in WORD)
    red, _, peak, _ = contacts(word)
    counts, heights = verify_move(red, len(word), peak, [7, 9, 13], [1, 1, 6], 19)
    direct = [correlation(heights, [19-x for x in heights], k)
              for k in range(1-len(word), len(word))]
    require(counts == direct and max(counts) == 17312
            and [i+1-len(word) for i,v in enumerate(counts) if v == max(counts)] == [32],
            "finite move of range 13/6")
    require(F(17312, 120*19**2) == F(2164,5415) < F(2,5), "normalized peak")


def centered_words():
    # At r=5, range two improves only at second order at the middle contacts.
    # At r=6, range two is exactly the blocked finite-amplitude threshold.
    for r, s, expected_peak, worst_slope in [(5, 2, 1279, 0), (6, 2, 1536, 0),
                                              (5, 3, 1261, -1)]:
        a = [0]*r + [1]*(2*r) + [0]*r
        b = [1-y for y in a]
        v = direction(a, s)
        contacts = list(range(-2*r, -r+1)) + list(range(r, 2*r+1))
        slopes = [correlation(v, b, k) - correlation(a, v, k) for k in contacts]
        require(max(slopes) == worst_slope, "centered-word contact slopes")
        heights = [16*y+z for y,z in zip(a, v)]
        other = [16-y for y in heights]
        peak = max(correlation(heights, other, k) for k in range(1-len(a), len(a)))
        require(peak == expected_peak, "centered-word peak with weight 1/16")


def mesh(knot_set):
    # A pair (i,j) encodes i+j*x for 0 < x < 1/2 and cap 5+x.
    lags = [(k,0) for k in knot_set]
    for k in knot_set:
        if k+1 in knot_set:
            lags.extend([(k,1), (k+1,-1)])
    distances = ([(j,0) for j in range(1,6)] + [(j,1) for j in range(6)]
                 + [(j,-1) for j in range(1,6)])
    return lags, distances


def sample_matrix(lags, distances, x):
    den = x.denominator
    num = x.numerator
    a = [int(ch) for ch in WORD for _ in range(den)]
    b = [1-y for y in a]
    columns = [direction(a, den*i+num*j) for i,j in distances]
    return [[F(correlation(v, b, den*i+num*j) - correlation(a, v, den*i+num*j), den)
             for v in columns] for i,j in lags]


def linear_solve(matrix, rhs):
    table = [[F(x) for x in row] + [F(b)] for row, b in zip(matrix, rhs)]
    for j in range(len(table)):
        p = next(i for i in range(j,len(table)) if table[i][j])
        table[j], table[p] = table[p], table[j]
        divisor = table[j][j]
        table[j] = [x/divisor for x in table[j]]
        for i, row in enumerate(table):
            if i != j and row[j]:
                factor = row[j]
                table[i] = [x-factor*y for x,y in zip(row, table[j])]
    return [row[-1] for row in table]


def interpolation_weights(nodes, point):
    result = []
    for x in nodes:
        f = F(1)
        for y in nodes:
            if y != x:
                f *= (point-y)/(x-y)
        result.append(f)
    return result


def interpolate(nodes, values, point):
    weights = interpolation_weights(nodes, point)
    return [sum(a*b for a,b in zip(weights, coordinates)) for coordinates in zip(*values)]


def cubic(x):
    return ((7858*x + 626177)*x - 931016)*x + 280604


def first_order_radius():
    _, _, _, active = contacts(WORD)
    lags, distances = mesh(active)
    at_quarter = sample_matrix(lags, distances, F(1,4))
    at_half = sample_matrix(lags, distances, F(1,2))

    def matrix(x):
        # Entries are affine throughout this interval of the range parameter.
        f = 4*x-1
        return [[a+f*(b-a) for a,b in zip(u,v)] for u,v in zip(at_quarter,at_half)]

    require(matrix(F(1,3)) == sample_matrix(lags, distances, F(1,3)), "affine pencil")
    row_ids = [lags.index(z) for z in
               [(-7,0),(6,0),(-7,-1),(-3,1),(1,1),(2,-1),(6,1),(7,-1)]]
    col_ids = [distances.index(z) for z in
               [(3,0),(1,1),(2,1),(4,1),(5,1),(3,-1),(4,-1),(5,-1)]]
    lo, hi = F(42154,100000), F(42155,100000)
    require(cubic(lo) > 0 > cubic(hi), "isolating interval")
    require(7858 % 7 != 0 and all(cubic(i) % 7 for i in range(7)), "no rational root")
    nodes = [lo+(hi-lo)*F(i,3) for i in range(4)]
    primal, dual = [], []
    for x in nodes:
        rows = matrix(x)
        square = [[rows[i][j] for j in col_ids] for i in row_ids]
        target = [4*x*cubic(x)]*len(square)
        primal.append(linear_solve(square, target))
        dual.append(linear_solve(list(zip(*square)), target))

    # Interpolating the strategies defines degree-three polynomial vectors.
    # Each sign test below has degree at most four on the isolating interval.
    samples = []
    for u in [F(i,4) for i in range(5)]:
        x = lo+(hi-lo)*u
        p = interpolate(nodes, primal, x)
        q = interpolate(nodes, dual, x)
        mat = matrix(x)
        target = 4*x*cubic(x)
        row_slack = [target-sum(weight*row[j] for weight,j in zip(p,col_ids)) for row in mat]
        col_slack = [sum(weight*mat[i][j] for weight,i in zip(q,row_ids))-target
                     for j in range(len(distances))]
        require(all(row_slack[i] == 0 for i in row_ids)
                and all(col_slack[j] == 0 for j in col_ids), "support equations")
        samples.append([*p,*q,*row_slack,*col_slack])
    bernstein = [[comb(4,j)*u**j*(1-u)**(4-j) for j in range(5)] for u in
                 [F(i,4) for i in range(5)]]
    for j, values in enumerate(zip(*samples)):
        coeff = linear_solve(bernstein, values)
        require(min(coeff) > 0 if j < 16 else min(coeff) >= 0, "Bernstein certificate")
    print("Verified both sides of the algebraic first-order range threshold.")


if __name__ == "__main__":
    curved_exchange()
    centered_words()
    print("Verified the centered-word controls on both sides of the range thresholds.")
    quadratic_obstruction()
    print("Verified the unrestricted-amplitude obstruction up to distance 2 and the 13/6 move.")
    first_order_radius()
