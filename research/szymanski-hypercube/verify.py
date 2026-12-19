"""Exact small checks of the fractional packing and the drift identities."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial


def legs(n, x, y):
    bits = [1 << i for i in range(n) if (x ^ y) & (1 << i)]
    for order in permutations(bits):
        arcs = set()
        a = x
        for bit in order:
            arcs.add((a, a ^ bit))
            a ^= bit
        assert a == y and len(arcs) == len(bits)
        yield frozenset(arcs), Q(1, factorial(len(bits)))


def example(n, perm):
    size = 1 << n
    assert sorted(perm) == list(range(size))
    arcs = [(x, x ^ (1 << i)) for x in range(size) for i in range(n)]
    loads = [dict.fromkeys(arcs, Q(0)) for _ in range(2)]
    routes = []
    for x, y in enumerate(perm):
        for z in range(size):
            for (left, p), (right, q) in product(legs(n, x, z), legs(n, z, y)):
                mass = p * q / size
                for load, leg in zip(loads, (left, right)):
                    for a in leg:
                        load[a] += mass
                if all(n <= 3 * len(leg) <= 2 * n for leg in (left, right)):
                    routes.append((left | right | {x}, mass))
    assert all(set(load.values()) == {Q(1, 2)} for load in loads)
    limit = Q(5, 4)
    events = list(routes)
    resources = arcs + list(range(size))
    for a in resources:
        degree = sum(w for e, w in routes if a in e)
        assert degree <= 1
        events.append((frozenset({a}), limit - degree))
    assert all(sum(r for y, r in events if a in y) == limit for a in resources)
    rate = {e: sum(r for y, r in events if e & y) for e, _ in routes}
    for a in resources:
        growth = sum(w * (rate[e] - limit) for e, w in routes if a in e)
        losses = sum(r * sum(w for e, w in routes if a in e and e & y)
                     for y, r in events if a not in y)
        assert growth == losses
    return len(routes)


def constants():
    gamma = Q(1, 10**6)
    p = 32
    assert 120 * p * gamma <= Q(1, 200)
    assert Q(34 * p, 200 * 40) < Q(1, 5)
    assert Q(1, 5) - Q(39 * p, 200) + Q(3 * p, 40) == -Q(91, 25)
    assert -Q(91, 25) + 2 == -Q(41, 25) < -gamma
    assert 2 * Q(1, 4) - Q(3, 5) < 0
    # Rate overcount per event, including repeated tuple entries.
    for hits in range(p + 1):
        for suppressed in (False, True):
            residual = hits - int(not suppressed and hits > 0)
            assert residual <= hits * (hits - 1) // 2 + int(suppressed) * hits


if __name__ == "__main__":
    constants()
    totals = [example(2, perm) for perm in permutations(range(4))]
    for perm in (range(8), reversed(range(8)), (0, 5, 6, 3, 4, 2, 7, 1)):
        totals.append(example(3, tuple(perm)))
    print(f"{len(totals)} permutations, {sum(totals)} retained labelled routes")
    print("Exact loads, compensation, overlap inequalities and exponents passed.")
