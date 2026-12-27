"""Check conditions (a), (b) and distinctness from the block list alone.  usage: check.py file...

The first line holds the number of points and lambda, every further line the points of one block. Blocks are
sets: the order of the points does not matter and a repeated point is an error. The exit status is 0 only if
every file passes. No check depends on assert statements.
"""
import sys
from collections import Counter
from itertools import combinations


def check(f):
    with open(f) as h:
        n, lam = map(int, h.readline().split()); blocks = [tuple(sorted(map(int, l.split()))) for l in h]
    if n < 2 or lam < 1: sys.exit(f'{f}: need at least 2 points and lambda at least 1: FAIL')
    for i, b in enumerate(blocks, 2):
        if not b or b[0] < 0 or b[-1] >= n or len(set(b)) != len(b):
            sys.exit(f'{f}: line {i} is not a nonempty set of points from 0 to {n - 1}: FAIL')
    distinct = len(set(blocks)) == len(blocks)
    through = [[] for _ in range(n)]
    cover = [Counter() for _ in range(n)]
    for i, b in enumerate(blocks):
        for p in b: through[p].append(i)
        for x, y in combinations(b, 2): cover[x][y] += 1
    low = min(cover[x][y] for x in range(n) for y in range(x + 1, n))
    high = max(max(c.values(), default=0) for c in cover)
    top = 0
    for i, b in enumerate(blocks):
        c = Counter(j for p in b for j in through[p] if j > i)
        if c: top = max(top, max(c.values()))
    ok = low >= lam and top <= lam and distinct
    print(f'{f}: points={n} lambda={lam} blocks={len(blocks)} distinct={distinct} '
          f'pair coverage {low}..{high}, largest intersection {top}: {"OK" if ok else "FAIL"}', flush=True)
    return ok


if len(sys.argv) < 2: sys.exit('usage: check.py file...')
if not all([check(f) for f in sys.argv[1:]]): sys.exit(1)
