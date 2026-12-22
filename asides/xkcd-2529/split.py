"""Independent exact solver using two half-walks and integer bitsets.

Use python3 split.py N K. Standard library only. Memory grows exponentially.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import sys


def halves(length):
    """All walks from the cut vertex, with no symmetry reductions."""
    path = [(0, 0)]
    occupied = set(path)

    def visit(x, y):
        if len(path) > length:
            yield path
            return
        for p in ((x, y-1), (x-1, y), (x, y+1), (x+1, y)):
            if p in occupied:
                continue
            path.append(p)
            occupied.add(p)
            yield from visit(*p)
            occupied.remove(p)
            path.pop()

    yield from visit(0, 0)


def rich_lines(points):
    """Canonical equations a*x + b*y = c, counted by unordered pairs."""
    pairs = Counter()
    for (x, y), (u, v) in combinations(points, 2):
        a, b = y-v, u-x
        g = gcd(a, b)
        if a < 0 or (a == 0 and b < 0):
            g = -g
        pairs[a//g, b//g, (y*u-x*v)//g] += 1
    for line, count in pairs.items():
        # A line containing s points appears in exactly s*(s-1)/2 pairs.
        yield line, (1+isqrt(1+8*count))//2


def solve(gap, k):
    if min(gap, k) < 1:
        raise ValueError("N and K must be positive")
    n = gap*k
    cut = (n+1)//2
    before = [cut-t for t in range(gap, cut+1, gap)]
    after = [t-cut for t in range(gap, n+1, gap) if t > cut]

    # Bit i represents the i-th right half. Only the cut vertex can be shared.
    used = defaultdict(int)
    marked = defaultdict(int)
    lines = defaultdict(lambda: defaultdict(int))
    base = [0]*(k+1)
    all_right = 0
    for i, path in enumerate(halves(n-cut)):
        bit = 1 << i
        all_right |= bit
        for p in path[1:]:
            used[p] |= bit
        pts = [path[j] for j in after]
        for p in pts:
            marked[p] |= bit
        maximum = min(k, 2)
        for line, s in rich_lines(pts):
            lines[line][s] |= bit
            maximum = max(maximum, s)
        # Any two distinct marbles anywhere guarantee a baseline of two.
        base[maximum] |= bit

    @lru_cache(None)
    def through(x, y):
        masks = defaultdict(int)
        for (a, b, c), counts in lines.items():
            if a*x + b*y == c:
                for s, mask in counts.items():
                    masks[s+1] |= mask
        return tuple(masks.items())

    @lru_cache(None)
    def on_line(a, b, c):
        mask = 0
        for (x, y), bits in marked.items():
            if a*x + b*y == c:
                mask |= bits
        return mask

    histogram = Counter()
    for path in halves(cut):
        forbidden = 0
        for p in path[1:]:
            forbidden |= used.get(p, 0)
        valid = all_right ^ forbidden
        if not valid:
            continue
        pts = [path[j] for j in before]
        hits = base.copy()
        # Candidates with one left marble and at least two right marbles.
        for p in pts:
            for size, mask in through(*p):
                hits[size] |= mask
        # Candidates with at least two left marbles, and any right count.
        for line, s in rich_lines(pts):
            hits[s] = all_right
            if after:
                hits[s+1] |= on_line(*line)
            for r, mask in lines.get(line, {}).items():
                hits[s+r] |= mask
        # Credit each compatible pair only to its largest candidate.
        for size in range(k, 0, -1):
            if hits[size]:
                matches = hits[size] & valid
                if matches:
                    histogram[size] += matches.bit_count()
                    valid ^= matches
                    if not valid:
                        break
        assert not valid
    return dict(sorted(histogram.items()))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: python3 split.py N K")
    h = solve(int(sys.argv[1]), int(sys.argv[2]))
    for m, number in h.items():
        print(m, number)
    total = sum(h.values())
    print("walks", total)
    print("mean", Fraction(sum(m*v for m, v in h.items()), total))
