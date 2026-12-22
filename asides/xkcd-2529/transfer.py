"""Direct evaluation of C_h in the finite formula, for short walks.

Python integers represent sets of sites and lines as bit masks.
Run without arguments for the checks through nine steps.
"""
from collections import defaultdict
from csv import DictReader
from itertools import combinations
from math import gcd
from pathlib import Path
import sys


def cumulative(gap, k):
    if min(gap, k) < 1:
        raise ValueError("N and K must be positive")
    n = gap*k
    points = [(x, y) for x in range(-n, n+1)
              for y in range(-n+abs(x), n-abs(x)+1)]
    index = {p: i for i, p in enumerate(points)}
    adj = {i: [index[q] for q in ((x-1,y), (x+1,y), (x,y-1), (x,y+1)) if q in index]
           for i, (x, y) in enumerate(points)}
    line_index = {}
    incident = [0]*len(points)
    for i, j in combinations(range(len(points)), 2):
        x, y = points[i]
        u, v = points[j]
        a, b, c = y-v, u-x, x*v-y*u
        g = gcd(a,b)*(-1 if a < 0 or (a == 0 and b < 0) else 1)
        key = a//g, b//g, c//g
        line_bit = 1 << line_index.setdefault(key, len(line_index))
        incident[i] |= line_bit
        incident[j] |= line_bit

    def count(h):
        # levels[r] represents lines with power at least r+1 in this monomial.
        origin = index[0, 0]
        row = {(origin, 1 << origin, (0,)*h): 1}
        for t in range(1, n+1):
            new = defaultdict(int)
            for (i, sites, levels), coefficient in row.items():
                for j in adj[i]:
                    if sites & (1 << j):
                        continue
                    updated = levels
                    if t % gap == 0:
                        lines = incident[j]
                        if not h or lines & levels[-1]:
                            continue
                        updated = (lines | levels[0],) + tuple(
                            curr | (prev & lines) for curr, prev in zip(levels[1:], levels))
                    new[j, sites | (1 << j), updated] += coefficient
            row = new
        return sum(row.values())

    return [count(h) for h in range(k+1)]


if __name__ == "__main__":
    if len(sys.argv) == 3:
        print(cumulative(int(sys.argv[1]), int(sys.argv[2])))
    elif len(sys.argv) == 1:
        num = 0
        with Path(__file__).with_name("exact.csv").open() as f:
            for row in DictReader(f):
                n, gap, k = (int(row[x]) for x in ("steps", "N", "K"))
                if n > 9:
                    break
                c = cumulative(gap, k)
                observed = [b-a for a,b in zip(c, c[1:])]
                expected = [int(row[f"count_{i}"]) for i in range(1, k+1)]
                if observed != expected:
                    raise ValueError((gap, k, observed, expected))
                num += 1
        print("Algebraic transfer verified for", num, "cases")
    else:
        raise SystemExit("Usage: python3 transfer.py [N K]")
