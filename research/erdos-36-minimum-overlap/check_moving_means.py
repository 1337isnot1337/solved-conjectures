#!/usr/bin/env python3
"""Exact checks for moving the cell means at tied shifts in Erdős 36."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_adjacent_contacts import autocorrelation, dot, midpoint_row, odd_column
from check_cell_transfers import check_implementation, columns, eliminate, expansions, gradients, slopes
from check_end_depths import data, dilate, endpoint_counts, moved_peak
from check_plateau_exchanges import correlate_heights, require


def row_derivative(v, k):
    def at(i):
        return v[i] if 0 <= i < len(v) else 0

    return [at(i+k) - at(i+k+1) + at(i-k-1) - at(i-k) for i in range(len(v))]


def skew(v, u, k):
    return dot(v, u[k:]) - dot(u, v[k:])


def monic_gcd(left, right):
    left, right = list(map(Fraction, left)), list(map(Fraction, right))
    while right:
        while len(left) >= len(right):
            scale = left[-1] / right[-1]
            shift = len(left) - len(right)
            for j, value in enumerate(right):
                left[shift+j] -= scale * value
            while left and left[-1] == 0:
                left.pop()
        left, right = right, left
    return tuple(value / left[-1] for value in left)


def check_reciprocal_rank():
    counts = {True: 0, False: 0}
    gcd_types = set()
    for length in range(2, 9):
        d = length-1
        for v in product((-1, 0, 1), repeat=length):
            if not v[0] or not v[-1] or sum(v):
                continue
            gcd = monic_gcd(v, v[::-1])
            sign = gcd[0]
            require(tuple(reversed(gcd)) == tuple(sign*x for x in gcd), "reciprocal gcd")
            degree = len(gcd)-1
            nullity = degree//2+1 if sign == 1 else (degree+1)//2
            rows = [row_derivative(v, j) for j in range(d)]
            _, pivots = eliminate(rows, length)
            require(len(pivots) == length-nullity, "rank from the reciprocal factor")
            full = len(pivots) == d
            require(full == (gcd in ((-1, 1), (-1, 0, 1))), "full unsigned rank")
            counts[full] += 1
            if full:
                gcd_types.add(gcd)
            probe = [2*i*i-3*i+1 for i in range(length)]
            for j, row in enumerate(rows):
                require(row == row_derivative(v, -j-1), "same derivative at opposite edges")
                require(dot(row, probe) == skew(v, probe, j+1)-skew(v, probe, j), "skew difference")
    require(len(gcd_types) == 2 and counts[False] > 0, "both full-rank cases and a rank defect")
    print(f"Reciprocal rank formula on {sum(counts.values())} balanced signed vectors, "
          f"{counts[True]} with full unsigned rank")


def check_example():
    a = list(map(int, "1100010000011111111101100001101000"))
    length = len(a)
    moved = {0, 5, 6, 7, 16, 24, 27, 30, 32, 33}
    v = [(1-2*bit)*int(i in moved) for i, bit in enumerate(a)]
    u = [-int(i in {16, 24, 30, 33}) for i in range(length)]
    _, _, peak, positive, negative = data(a)
    contacts = positive + [-k for k in negative]
    require((peak, positive, negative) == (8, [2,3,4,5,7,8,9,10], [7,8,9,10]) and
            endpoint_counts(a, contacts) == (17,17), "three runs of four and all endpoints")
    require(expansions(columns(a), [v])[0] == 33 and
            expansions([odd_column(a, j) for j in range(1,length)], [u])[0] == 33, "distance spans")
    require(slopes(gradients(a, contacts), v) == [-2,-1,-2,-2,-3,0,0,-3,-2,0,0,-2],
            "native slopes at every maximizing shift")
    residual = (-9, -8, 8, 9)
    require(all(autocorrelation(v,k) == 0 and autocorrelation(u,k) == 1 for k in residual),
            "native and detail autocorrelations")
    for k in (8, -9):
        require(all(midpoint_row(a,k)[i] == 0 for i in moved) and
                dot(row_derivative(v,k), u) == -4, "both intervals forced flat at first order")
    split = [h for x,y in zip(v,u) for h in (2*x-y,2*x+y)]
    for k in range(1-length,length-1):
        # Fine cells have width 1/2 and split is twice the physical direction.
        require(autocorrelation(split,2*k) == 8*autocorrelation(v,k)+2*autocorrelation(u,k),
                "aligned autocorrelation of a half-cell direction")
        predicted = (4*(autocorrelation(v,k)+autocorrelation(v,k+1))
                     -2*dot(row_derivative(v,k),u)-autocorrelation(u,k)-autocorrelation(u,k+1))
        require(autocorrelation(split,2*k+1) == predicted, "mixed curvature at every half shift")
    for epsilon in (Fraction(1,8), Fraction(2,7)):
        f = [x+epsilon*y for x,y in zip(a,v)]
        for j in range(length):
            left = midpoint_row(f,j)
            right = midpoint_row(f,-j-1)
            require(all(x-y == -int(i==j)-int(i==length-1-j)
                        for i,(x,y) in enumerate(zip(left,right))), "difference of opposite rows")
            for k in (j,-j-1):
                require(midpoint_row(f,k) == [x+epsilon*y for x,y in
                        zip(midpoint_row(a,k),row_derivative(v,k))], "fractional-parent row")

    for e in (1, 2, 3, 5, 8):
        cells = dilate(a,e)
        fine = dilate(cells,2)
        repeated_v, repeated_u = dilate(v,e), dilate(u,e)
        # The integer change is 2e times the direction in the proof.
        change = [h for x,y in zip(repeated_v,repeated_u) for h in (2*e*x-y,2*e*x+y)]
        require(all(change[2*i]+change[2*i+1] == 4*e*x for i,x in enumerate(repeated_v)),
                "mean in each dilated native cell")
        overlaps = correlate_heights(fine,1)
        active = [i+1-len(fine) for i,c in enumerate(overlaps) if c == 2*e*peak]
        linear = slopes(gradients(fine,active), change)
        flat = [k for k,x in zip(active,linear) if x == 0]
        expected = [*range(-18*e,-16*e+1), *range(16*e,18*e+1)]
        require(max(linear) == 0 and flat == expected, "complete first-order-flat intervals")
        for k in flat:
            require(autocorrelation(change,k) == (6*e if k % 2 else 2*e),
                    "strict curvature throughout each forced interval")
        if e == 1:
            heights = [4*x+y for x,y in zip(fine,change)]
            require(moved_peak(heights,4) == (Fraction(127,272), [-18,-16,16,18]), "full peak")
            rank, (coeff,) = expansions(columns(fine), [change])
            require(rank == 66, "half-grid distance rank")
            target = Fraction(134217727,285212672)
            check_implementation(fine, change, coeff, 4096, target, [-18,-16,16,18])
            require(Fraction(8,17)-target == Fraction(1,285212672), "ordinary exchange deficit")
    print("34 cells, full normalized peak 127/272, ordinary exchange deficit 1/285212672")
    print("Strict curvature across both forced intervals at dilations 1, 2, 3, 5 and 8")


if __name__ == "__main__":
    check_reciprocal_rank()
    check_example()
