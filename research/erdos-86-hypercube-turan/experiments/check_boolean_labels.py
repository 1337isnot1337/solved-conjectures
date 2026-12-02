from collections import Counter
from itertools import combinations, permutations
from math import isclose, sqrt

for n in range(3, 9):
    compare = Counter()
    for i, j, h in permutations(range(n), 3):
        for x in range(1 << n):
            if (x >> i | x >> j) & 1:
                continue
            if x >> h & 1:
                key = (x ^ (1 << h), x ^ (1 << i))
            else:
                key = (x ^ (1 << i), x ^ ((1 << i) | (1 << j) | (1 << h)))
            compare[key] += 1
    assert len(compare) == n * (n - 1) // 2 * (1 << (n - 2))
    assert set(compare.values()) == {2 * (n - 2)}
print('Uniform two-rank comparison verified in dimensions 3–8')

for n in (3, 4):
    e = [(x, x | 1 << i) for x in range(1 << n) for i in range(n) if not x >> i & 1]
    ix = {edge: i for i, edge in enumerate(e)}
    squares = []
    for i, j in combinations(range(n), 2):
        for x in range(1 << n):
            if (x >> i | x >> j) & 1:
                continue
            y, z, w = x | 1 << i, x | 1 << j, x | 1 << i | 1 << j
            squares.append(sum(1 << ix[edge] for edge in ((x, y), (x, z), (y, w), (z, w))))
    count = 0
    for labels in range(1 << (1 << n)):
        pair_masks = [0] * 4
        for k, (x, y) in enumerate(e):
            pair_masks[2 * (labels >> x & 1) + (labels >> y & 1)] |= 1 << k
        for rule in range(16):
            g = sum(p for i, p in enumerate(pair_masks) if rule >> i & 1)
            if any(g & s == s for s in squares):
                continue
            density = g.bit_count() / len(e)
            assert density <= 0.5 + 1.5 / sqrt(n)
            count += 1
    print(f'Q{n}: all {16 * (1 << (1 << n))} model pairs classified, {count} square-free')
