"""Check conditions (a), (b) and distinctness from the block list alone.  usage: check.py file..."""
import sys
from collections import Counter
from itertools import combinations
for f in sys.argv[1:]:
    with open(f) as h:
        n, lam = map(int, h.readline().split()); blocks = [tuple(map(int, l.split())) for l in h]
    assert all(len(set(b)) == len(b) and 0 <= min(b) and max(b) < n for b in blocks)
    through = [[] for _ in range(n)]
    cover = [Counter() for _ in range(n)]
    for i, b in enumerate(blocks):
        for p in b: through[p].append(i)
        for x, y in combinations(sorted(b), 2): cover[x][y] += 1
    low = min((cover[x][y] for x in range(n) for y in range(x + 1, n)), default=0)
    high = max(max(c.values(), default=0) for c in cover)
    top = 0
    for i, b in enumerate(blocks):
        c = Counter(j for p in b for j in through[p] if j > i)
        if c: top = max(top, max(c.values()))
    ok = low >= lam and top <= lam and len(set(blocks)) == len(blocks)
    print(f'{f}: points={n} lambda={lam} blocks={len(blocks)} distinct={len(set(blocks)) == len(blocks)} '
          f'pair coverage {low}..{high}, largest intersection {top}: {"OK" if ok else "FAIL"}')
    assert ok
