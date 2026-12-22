"""Necessary conditions for a short two-anchor sweep. Print one DIMACS instance.

The first projection numbers n points from 0 to n-1. The three points
starting at index r reverse, with at most one extra inverted pair.
The two required six-point chains are assumptions, even if n is below 21.
"""

import argparse
from itertools import combinations
import sys


def instance(n, r):
    if not 0 <= r <= n - 6:
        raise ValueError("need room for the triple and three later points")

    points = range(n)
    ids = {}
    clauses = []

    def bit(*key):
        return ids.setdefault(key, len(ids) + 1)

    def put(*literals):
        clauses.append(literals)

    def packet(values):
        # No alternating subsequence of length three in four signs.
        for i, j, k in combinations(values, 3):
            put(-i, j, -k)
            put(i, -j, k)

    down = {e: bit("down", *e) for e in combinations(points, 2)}
    turn = {e: bit("turn", *e) for e in combinations(points, 3)}

    reversed_pairs = set(combinations(range(r, r + 3), 2))
    optional = []
    for (i, j), d in down.items():
        if (i, j) in reversed_pairs:
            put(d)
        elif j == i + 1 or (i, j) in ((r - 1, r + 2), (r, r + 3)):
            optional.append(d)
        else:
            put(-d)
    for i, j in combinations(optional, 2):
        put(-i, -j)

    for (i, j, k), sign in turn.items():
        put(-down[i, j], sign)
        put(down[i, j], -down[j, k], -sign)
        packet((-down[i, j], -down[i, k], -down[j, k], sign))
    for four in combinations(points, 4):
        packet([turn[t] for t in combinations(four, 3)])

    for i, j, k, l, m in combinations(points, 5):
        a, b, c = turn[i, j, k], turn[j, k, l], turn[k, l, m]
        put(a, b, c)  # No 5-cap.
        put(down[i, j], -a, -b, -c)  # A 5-cup starts by falling.

    # Lengths in the four path indicators count edges.
    for i, k in down:
        if k - i < 4:
            continue
        c2 = bit("cap2", i, k)
        c3 = bit("cap3", i, k)
        u4 = bit("cup4", i, k)
        u5 = bit("cup5", i, k)
        put(-u5, -c2)
        put(-u4, -c3)
        put(-u5, u4)
        inside = range(i + 1, k)
        for j in inside:
            put(turn[i, j, k], c2)
        for j, l in combinations(inside, 2):
            put(turn[i, j, l], turn[j, l, k], c3)
        for j, l, m in combinations(inside, 3):
            put(-down[i, j], -turn[j, l, m], -turn[l, m, k], u4)
        for h in range(i):
            put(-down[h, i], -u4, bit("cup5", h, k))
            put(-down[h, i], -u5)

    # A cup beginning a,b,c and a cap in the second order beginning c,b,a.
    # Their last four vertices are in the same order in both projections.
    for sign, start in ((1, r + 2), (-1, r)):
        witnesses = []
        for d, e, f in combinations(range(r + 3, n), 3):
            w = bit("tail", sign, d, e, f)
            witnesses.append(w)
            put(-w, sign * turn[start, d, e])
            put(-w, sign * turn[d, e, f])
            put(-w, -down[start, d])
            put(-w, -down[d, e])
            put(-w, -down[e, f])
        put(*witnesses)

    return ids, clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int, help="first index of the triple")
    parser.add_argument("-n", type=int, default=21, help="number of ordinary points")
    args = parser.parse_args()
    indices, clauses = instance(args.n, args.r)
    print("p cnf", len(indices), len(clauses))
    sys.stdout.writelines(" ".join(map(str, row)) + " 0\n" for row in clauses)


if __name__ == "__main__":
    main()
