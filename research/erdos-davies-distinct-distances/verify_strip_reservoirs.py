"""Exact combinatorial checks for the strip extension."""
from itertools import product
from random import Random


rng = Random(657)
count = 0
for _ in range(480):
    d = rng.randrange(1, 10)
    starts = [0, 6*d, 12*d]
    intervals = [range(i, i+d+1) for i in starts]
    for x, y in product(rng.sample(range(-d,14*d),12),repeat=2):
        assert any(all(abs(x-z)>=d and abs(y-z)>=d for z in I)
                   for I in intervals)
        for p in intervals[0]:
            for q in intervals[1]:
                assert max(abs(p-x),abs(q-x)) >= d
        count += 1
for _ in range(2400):
    K = rng.randrange(2,12)
    a = K + rng.randrange(1,7)
    xs = [0]
    while xs[-1] < 100:
        xs.append(xs[-1]+rng.randrange(1-K,K+1))
    hits = [next(x for x in xs if x>=j*a) for j in range(1,100//a+1)]
    assert all(j*a <= x <= j*a+K for j,x in enumerate(hits,1))
    assert all(y-x>=a-K for x,y in zip(hits,hits[1:]))
print(f"{count} reservoir and pin checks plus 2400 crossing trials passed")
