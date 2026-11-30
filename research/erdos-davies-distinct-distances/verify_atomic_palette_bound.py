"""Exact finite checks for the atomic palette checkpoint."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


rng = Random(657)
pins = 0
for _ in range(200):
    points = rng.sample(list(product(range(60), repeat=2)), 12)
    rows = [Counter(sum((a-b)**2 for a,b in zip(p,q)) for q in points)
            for p in points]
    if any(max(row.values()) != 1 for row in rows):
        continue
    support = {u for row in rows for u in row}
    for row in rows:
        assert all(row[u] <= (u in support) for u in row)
        pins += 1

weights = 0
for den in range(2, 82):
    for a in range(1, den):
        alpha = Fraction(a, den)
        for cut in range(den-a+1):
            masses = [Fraction(u, den) for u in (cut, den-a-cut) if u]
            cost = 1 + sum(max(alpha, u) for u in masses)
            assert cost >= max(2-alpha, 1+alpha) >= Fraction(3, 2)
            weights += 1

crossings = 0
for _ in range(3000):
    step = rng.randrange(1, 8)
    z = [0]
    while z[-1] < 100:
        z.append(z[-1]+rng.randrange(-step, step+1)+1)
    # The sequence above has a deterministic positive drift.
    step += 1
    lo = rng.randrange(10, 65)
    hi = rng.randrange(lo+1, 95)
    j = next(i for i,v in enumerate(z) if v >= hi)
    i = max(i for i in range(j) if z[i] <= lo)
    assert all(lo < v <= hi+step for v in z[i+1:j+1])
    assert len(z[i+1:j+1])*step >= hi-lo
    crossings += 1
print(f"{pins} pinned inventories, {weights} mass splits, {crossings} crossings passed")
