"""Exact finite checks for the two-pin chain inequality."""
from itertools import combinations, product
from math import isqrt
from random import Random


def d2(a, b):
    return sum((x-y)**2 for x, y in zip(a, b))


def check(chain, a, b):
    assert a != b
    step2 = max(d2(x, y) for x, y in zip(chain, chain[1:]))
    assert step2 == isqrt(step2)**2
    diameter2 = max(d2(x, y) for x, y in combinations(chain, 2))
    whole2 = max(d2(x, y) for x, y in combinations(chain+[a, b], 2))
    da = [d2(x, a) for x in chain]
    db = [d2(x, b) for x in chain]
    beta = max(max(da)-min(da), max(db)-min(db))
    for z, qa, qb in zip(chain, da, db):
        dot = sum((p-u)*(v-u) for p, u, v in zip(z, a, b))
        assert qa-qb == 2*dot-d2(a,b)
    # After scaling back from diameter one, the upper bound is
    # sqrt(diameter2) <= 2*step + 5*sqrt(beta*sqrt(whole2/d2(a,b))).
    # Test it exactly by isolating the integer and the two radicals.
    # If d <= 2*step the result is immediate. Otherwise a failed
    # inequality is equivalent to t*(d-2*step)^2 > 25*beta*D.
    q = 2*isqrt(step2)
    if diameter2 <= q*q:
        return
    # Square, then rearrange to get U <= V*sqrt(diameter2).
    U = d2(a,b)*((diameter2+q*q)**2+4*q*q*diameter2)-625*beta*beta*whole2
    V = 4*q*(diameter2+q*q)*d2(a,b)
    assert U <= 0 or U*U <= V*V*diameter2


rng = Random(657)
count = 0
examples = [
    [(j, 0) for j in range(-25, 26)],
    [(0,j) for j in range(-25, 26)],
    [(x,y) for x,y in [(3,0),(3,1),(2,1),(2,2),(1,2),(1,3),(0,3)]],
    [(0,-12),(0,12)],
]
for chain in examples:
    pins = list(product(range(-4, 5), repeat=2))
    for a, b in combinations(pins, 2):
        check(chain, a, b)
        count += 1
for _ in range(2000):
    chain = [(0, 0)]
    for _ in range(16):
        x, y = chain[-1]
        h, k = rng.choice([(1,0),(-1,0),(0,1),(0,-1)])
        chain.append((x+h,y+k))
    a, b = rng.sample(list(product(range(-7, 8), repeat=2)), 2)
    check(chain, a, b)
    count += 1
print(f"{count} exact two-pin chain cases passed")
