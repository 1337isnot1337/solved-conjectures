"""Exact checks for the cross-palette defect checkpoint."""
from fractions import Fraction
from random import Random


rng = Random(657)
for _ in range(2500):
    n = rng.randrange(25, 120)
    K = rng.randrange(1, 8)
    a = K + rng.randrange(1, 6)
    levels = [0]
    # Net progress is forced every two steps; each step has size at most K.
    while levels[-1] < n:
        levels.append(levels[-1] - rng.randrange(K))
        levels.append(levels[-1] + K)
    selections = [next(v for v in levels if v >= j*a)
                  for j in range(1, n//a + 1)]
    assert all(j*a <= v <= j*a+K for j,v in enumerate(selections, 1))
    assert all(v-u >= a-K for u,v in zip(selections, selections[1:]))
    l, r = sorted(rng.sample(range(n), 2))
    count = sum(l <= v <= r for v in selections)
    assert count <= 1 + Fraction(r-l, a-K)

    palette = set(rng.sample(range(-1000, 1001), n))
    k = rng.randrange(n)
    absent1 = rng.sample(sorted(palette), k)
    absent2 = rng.sample(sorted(palette), k)
    width = max(palette)-min(palette)
    kept1 = palette.difference(absent1)
    kept2 = palette.difference(absent2)
    assert abs(sum(kept1)-sum(kept2)) <= k*width

print("2500 exact chain-selection and missing-sum pairs passed")
