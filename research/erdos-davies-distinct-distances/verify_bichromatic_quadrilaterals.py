"""Verify the two-involution classification and cyclic-color obstruction."""

from itertools import combinations, permutations, product
from random import Random


def sub(a, b):
    return (a[0]-b[0], a[1]-b[1])


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]


def d2(a, b):
    v = sub(a, b)
    return dot(v, v)


def match(a, b, c, d):
    if (d[0]+b[0], d[1]+b[1]) == (a[0]+c[0], a[1]+c[1]):
        return True
    # Reflect b across the perpendicular bisector of a,c. Clearing
    # the squared norm of c-a gives this integer-only identity.
    u = sub(c, a)
    coeff = dot(u, u) - 2*dot(sub(b, a), u)
    return all((d[i]-b[i])*dot(u, u) == coeff*u[i] for i in (0, 1))


def main():
    grid = list(product(range(5), range(4)))
    rng = Random(657)
    isosc_free = [[(0, 0), (0, 1), (2, 0), (2, 1)]]
    for _ in range(120):
        pts = []
        for p in rng.sample(grid, len(grid)):
            q = pts + [p]
            if all(len({d2(x, y) for x, y in combinations(t, 2)}) == 3
                   for t in combinations(q, 3)):
                pts = q
        isosc_free.append(pts)
    both = 0
    for pts in isosc_free:
        for s in combinations(pts, 4):
            distinct = len({d2(x, y) for x, y in combinations(s, 2)})
            cycles = [(a, b, c, d) for a, b, c, d in permutations(s)
                      if d2(a, b) == d2(c, d) and d2(b, c) == d2(d, a)]
            assert bool(cycles) == (distinct <= 4)
            assert all(match(*cycle) for cycle in cycles)
            both += len(cycles)
    for k in range(3, 22, 2):
        assert not any((a+b-c-d) % k == 0 and (b+c-d-a) % k == 0
                       for a, b, c, d in permutations(range(k), 4))
    print(f"{len(isosc_free)} inventories, {both} oriented cycles, and ten odd moduli passed")


if __name__ == "__main__":
    main()
