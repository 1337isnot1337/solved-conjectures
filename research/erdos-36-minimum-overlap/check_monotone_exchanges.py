"""Exact certificates for decreasing ordinary distance exchanges on the two words."""
import sys
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, pairwise, product
from math import comb, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_exchange_range import correlation, direction, require

TEN = "0000010110011110101111111010110011000000"
SEVENTEEN = "11111100010110000110000000001100010011111111"


def contacts(a):
    b = [1-x for x in a]
    counts = {k: correlation(a, b, k) for k in range(1-len(a), len(a))}
    m = max(counts.values())
    active = [k for k in counts if counts[k] == m]
    pairs = [(i, i+k) for k in active for i in range(len(a))
             if 0 <= i+k < len(a) and a[i] and b[i+k]]
    require(len({i for i, j in pairs}) == len({j for i, j in pairs}) == len(a)//2,
            "every cell is an endpoint of a maximizing pair")
    return m, active


def endpoint_margins():
    a = list(map(int, TEN))
    b = [1-x for x in a]
    m, active = contacts(a)
    require(m == 8 and set(range(9, 19)) <= set(active), "ten contacts")
    steps = [direction(a, s) for s in range(1, len(a))]
    cutoffs = list(zip(*(accumulate(v) for v in zip(*steps))))
    sizes = [sum(map(abs, v)) for v in cutoffs]
    slopes = {k: [correlation(v, b, k)-correlation(a, v, k) for v in cutoffs] for k in active}
    cases = [
        ([6, 7, 10], [631, 132, 1105], F(23, 1868), [2, 6, 34], [8, 24, 3], False),
        ([-11, -7, -3, -2, -1, 9], [1645, 1131, 3756, 14186, 12424, 4565],
         F(9353, 75414), [39, 25, 27, 28, 31, 32], [104097, -20, -550, -2590, -24550, -75690], True),
    ]
    for rows, probabilities, margin, radii, weights, reverse in cases:
        residual = [sum(w*slopes[k][s] for k, w in zip(rows, probabilities))
                    - sum(probabilities)*margin*size for s, size in enumerate(sizes)]
        require(max(residual) == residual[-1] == 0 if reverse else min(residual) == 0,
                "dual inequalities for every cutoff")
        require(all(w < 0 for w in weights[1:]) if reverse else min(weights) > 0,
                "primal coefficient order")
        v = [sum(w*cutoffs[r-1][i] for w, r in zip(weights, radii)) for i in range(len(a))]
        require(all((1-2*x)*y >= 0 for x, y in zip(a, v)), "inward primal witness")
        require(max(correlation(v, b, k)-correlation(a, v, k) for k in active)
                == margin*sum(map(abs, v)), "sharp primal margin")


def plus(p, q):
    out = [0]*max(len(p), len(q))
    for values in (p, q):
        for j, x in enumerate(values):
            out[j] += x
    return out


def times(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def square_argument(p):
    out = [0]*(2*len(p)-1)
    out[::2] = p
    return out


# Each row fixes a scale interval, a cell, its side, and a covering by
# amplitude intervals with their protecting lags. Intervals are dyadic.
NATIVE = [
    (0, 1, 33, 0, [(0, 0, -7)]), (2, 2, 18, 0, [(0, 0, -9)]),
    (24, 5, 18, 0, [(0, 1, -8), (2, 2, -8), (3, 2, -10)]),
    (25, 5, 18, 0, [(0, 1, -8), (2, 2, -8), (6, 3, -7), (7, 3, -2)]),
    (13, 4, 18, 0, [(0, 0, -7)]), (7, 3, 18, 0, [(0, 0, -5)]),
]
REFINED = [
    (0, 1, 33, 0, [(0, 0, -7)]), (2, 2, 33, 0, [(0, 0, -9)]),
    (6, 3, 18, 1, [(0, 1, -8), (2, 2, -8), (3, 2, -10)]),
    (56, 6, 18, 1, [(0, 1, -8), (2, 2, -8), (12, 4, -9), (13, 4, -10), (7, 3, -10)]),
    (57, 6, 18, 1, [(0, 1, -8), (2, 2, -8), (3, 2, -6)]),
    (29, 5, 18, 1, [(0, 0, -7)]), (15, 4, 18, 1, [(0, 0, -5)]),
]


def unit_cover(entries):
    edge = F(0)
    for j, depth, *_ in entries:
        require(F(j, 2**depth) == edge, "dyadic cover has a gap or overlap")
        edge = F(j+1, 2**depth)
    require(edge == 1, "complete cover")


@cache
def bernstein(p, degree):
    # Integer control coefficients under a common positive scaling.
    scale = lcm(*(comb(degree, j) for j in range(degree+1)))
    require(len(p) <= degree+1, "polynomial degree bound")
    weights = [x*(scale//comb(degree, j)) for j, x in enumerate(p)]
    return tuple(sum(comb(i, j)*x for j, x in enumerate(weights[:i+1])) for i in range(degree+1))


@cache
def restricted(p, degree, j, depth):
    if depth == 0:
        return bernstein(p, degree)
    row = restricted(p, degree, j//2, depth-1)
    side = j % 2
    edge = []
    while row:
        edge.append(row[-1 if side else 0] << (len(row)-1))
        row = tuple(x+y for x, y in pairwise(row))
    return tuple(reversed(edge)) if side else tuple(edge)


def geometric_obstruction():
    a = list(map(int, SEVENTEEN))
    b = [1-x for x in a]
    size = len(a)
    m, active = contacts(a)
    require(m == 9 and set(range(-18, -1)) <= set(active), "seventeen consecutive contacts")
    sides = [[[a[i+sign*s]-a[i] if 0 <= i+sign*s < size else 0 for s in range(1, size)]
              for i in range(size)] for sign in [-1, 1]]
    steps = [direction(a, s) for s in range(1, size)]

    @cache
    def pair(k, first, second):
        out = []
        for i in range(max(0, -k), min(size, size-k)):
            out = plus(out, times(sides[first][i], sides[second][i+k]))
        return out

    for native, rows in [(True, NATIVE), (False, REFINED)]:
        unit_cover(rows)
        degree = 84 if native else 173
        for j, depth, i, side, amplitudes in rows:
            unit_cover(amplitudes)
            left, right = sides[side][i], sides[1-side][i]
            norm = [(1-2*a[i])*x for x in plus(left, right if native else [0]+right)]
            require(min(norm) >= 0 and norm[0] > 0, "positive amplitude normalization")
            for t, level, k in amplitudes:
                require(k in active, "protecting original contact")
                slope = [correlation(v, b, k)-correlation(a, v, k) for v in steps]
                base = times(norm, slope)
                x = plus(pair(k, 0, 0), pair(k, 1, 1))
                y = plus(pair(k, 0, 1), pair(k, 1, 0))
                costs = [plus(x, y)]
                if not native:
                    base = times([2, 2, 2, 2], square_argument(base))
                    # Common denominator 2(1+x)(1+x^2) times the four endpoint choices.
                    ax = ([1, 1, 2, 2, 1, 1], [2, 0, 4, 0, 2])
                    by = ([0, 0, 4, 4], [0, 4, 0, 4])
                    costs = [plus(times(u, square_argument(x)), times(v, square_argument(y)))
                             for u, v in product(ax, by)]
                initial = restricted(tuple(base), degree, j, depth)
                for cost in costs:
                    final = restricted(tuple(cost), degree, j, depth)
                    require(all((2**level)*p >= max(t*s, (t+1)*s) for p, s in zip(initial, final)),
                            "protecting polynomial on the whole rectangle")


def cutoff_edges(a, r):
    out = []
    for i, bit in enumerate(a):
        common = sum(a[j]-bit for j in range(max(0, i-r+1), min(len(a), i+r)))
        left = a[i-r]-bit if i >= r else 0
        right = a[i+r]-bit if i+r < len(a) else 0
        out.append((common+left, common+right))
    return out


def overlap(edges, k, t):
    total = F(0)
    for i, (x, y) in enumerate(edges):
        for offset, lo, hi in [(0, 0, 1-t), (1, 1-t, 1)]:
            j = i+k+offset
            if 0 <= j < len(edges):
                o, p = edges[j]
                fl, fh = x+(y-x)*lo, x+(y-x)*hi
                bl, bh = 1-o-(p-o)*(lo+t-offset), 1-o-(p-o)*(hi+t-offset)
                total += (hi-lo)*((fl+fh)*(bl+bh)+fl*bl+fh*bh)/6
    return total


def cubic_upper(row, depth=4):
    if depth == 0:
        return max(row)
    levels = [row]
    while len(levels[-1]) > 1:
        last = levels[-1]
        levels.append([(x+y)/2 for x, y in pairwise(last)])
    return max(cubic_upper([z[0] for z in levels], depth-1),
               cubic_upper([z[-1] for z in reversed(levels)], depth-1))


def cutoff_witness(word, radii, weights, den, bound):
    a = list(map(int, word))
    cutoffs = [cutoff_edges(a, r) for r in radii]
    edges = [tuple(bit+sum(F(w, den)*v[i][side] for w, v in zip(weights, cutoffs))
                   for side in (0, 1)) for i, bit in enumerate(a)]
    require(all(0 <= x <= 1 for cell in edges for x in cell), "continuous box")
    require(sum(x+y for x, y in edges) == len(a), "continuous balance")
    slopes = [y-x for x, y in edges]
    for k in range(-len(a), len(a)):
        u, v, w, z = [overlap(edges, k, F(j, 3)) for j in range(4)]
        controls = [u, 3*v-3*w/2-5*u/6+z/3, 3*w-3*v/2-5*z/6+u/3, z]
        r, s = [correlation(slopes, slopes, h) for h in (k, k+1)]
        corrected = [y+F((3-j)*r+j*s, 36) for j, y in enumerate(controls)]
        require(max(cubic_upper(controls), cubic_upper(corrected)) < bound,
                "all subdivisions and the limiting continuous kernel")


if __name__ == "__main__":
    endpoint_margins()
    geometric_obstruction()
    cutoff_witness(TEN, [3, 8], [4, 1], 42, 8-F(1, 48))
    cutoff_witness(SEVENTEEN, [9], [1], 16, 9-F(1, 32))
    print("Verified both sharp endpoint margins, all 26 geometric rectangles, and both all-grid moves.")
