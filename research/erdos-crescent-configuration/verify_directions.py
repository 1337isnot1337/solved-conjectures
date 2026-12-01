#!/usr/bin/env python3
"""Sanity checks for direction energy and the finite circle model."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

P = 1_000_000_007  # prime, larger than every coordinate tested
RNG = Random(217)


def diff(a, b):
    return tuple(x - y for x, y in zip(a, b))


def check_model(B):
    D = {diff(a, b) for a, b in product(B, repeat=2)}
    S = {diff(a, b) for a, b in product(D, repeat=2)}
    M = 16 * len(S)
    assert 6 * M < P
    while True:
        u, v = RNG.randrange(P), RNG.randrange(P)
        def character(p):
            return (p[0] * u + p[1] * v) % P
        if all(M * min(y, P - y) > 3 * P
               for x in S if x != (0, 0) for y in [character(x)]):
            break
    J = {M * character(p) // P for p in B}
    assert len(J) == len(B)
    assert all(a + c != 2 * b for a, b, c in combinations(sorted(J), 3))


def check_directions(A):
    r = Counter(diff(q, p) for p, q in product(A, repeat=2))
    classes = defaultdict(list)
    for (x, y), multiplicity in r.items():
        if x or y:
            classes[x*x + y*y].append(multiplicity)
    E = sum(m*m for m in r.values())
    for counts in classes.values():
        assert sum(counts)**2 <= len(counts)*sum(x*x for x in counts)
    for rho, counts in classes.items():
        vecs = {v: m for v, m in r.items() if v[0]**2 + v[1]**2 == rho}
        for c, s in [(1, 0), (0, 1), (-1, 0), (0, -1)]:
            energy = sum(m*vecs.get((c*x-s*y, s*x+c*y), 0)
                         for (x,y), m in vecs.items())
            assert energy <= sum(m*m for m in counts) <= E


if __name__ == "__main__":
    for _ in range(120):
        xs = RNG.sample(range(-10, 11), RNG.randrange(3, 9))
        check_model([(x, x*x) for x in xs])
        check_directions(RNG.sample(list(product(range(5), repeat=2)), len(xs)))
    print("120 exact progression-model and direction inventories passed")
