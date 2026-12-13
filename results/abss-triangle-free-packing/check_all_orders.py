"""Exact finite cross-checks of the all-orders triangle-free packing proof."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

N = 9
V = range(N)
cycle = {(x, (x + t) % N) for x in V for t in (-1, 1)}
triangles = {(x, y) for x, y in product(V, repeat=2) if x != y and x // 3 == y // 3}


def one_step(rows, cols):
    """Use an asymmetric circulant choice with uniform margins."""
    w = [2, 1, 0, 1, 1, 2, 0, 1, 1]
    mass = {(x, i): w[(i - x) % N] for x, i in product(V, repeat=2)}
    total = sum(mass.values())
    assert all(sum(mass[x, i] for x in V) == total // N for i in V)
    assert all(sum(mass[x, i] for i in V) == total // N for x in V)

    def count(events):
        return sum(mass[e] for e in events)

    hits = {(x, i): {(y, j) for y, j in mass if (x, y) in rows and (i, j) in cols}
            for x, i in mass}
    safe = {a: total - count(hits[a]) for a in mass}
    strict = 0
    for (x, y), (i, j) in product(rows, cols):
        a, b = (x, i), (y, j)
        assert not hits[a] & hits[b]
        unstruck = mass.keys() - hits[a] - hits[b]
        assert count(unstruck) * total < safe[a] * safe[b]
        for k in (2, 3):
            if k == 2:
                deleted = {(z, q) for z, q in mass if q in (i, j)}
            else:
                deleted = {(z, q) for z, q in mass if z in (x, y) or q == j}
            loss = count(unstruck & deleted)
            scaled = Fraction(count(unstruck - deleted) * total, safe[a] * safe[b])
            assert scaled <= 1 - Fraction(loss, total)
            strict += scaled < 1 - Fraction(loss, total)

    for x, i in mass:
        a = (x, i)
        shared = 0
        for j in V:
            b = (x, j)
            overlap = count(hits[a] & hits[b])
            shared += overlap
            keep = {e for e in mass.keys() - hits[a] - hits[b] if e[0] != x}
            scaled = Fraction(count(keep) * total, safe[a] * safe[b])
            assert scaled <= 1 - Fraction(1, N) + Fraction(2 * overlap, total)
        assert shared == 2 * count(hits[a])
    print(f"{strict} strict edge-product tests, {N**3} common-row tests")


def rotations():
    """Compare closed paths with the three-transition expression, then rotate."""
    allowed = {(x, i) for x, i in product(V, repeat=2)
               if not any((x, y) in cycle and (i, y) in cycle for y in V)}
    steps = {1: 1, 3: 2, 4: 1, 5: 1, 6: 1, 8: 1}
    assert {((i - x) % N) for x, i in allowed} == steps.keys()
    steps[0] = sum(steps.values())
    length = 6
    powers = [[int(i == 0) for i in V]]
    for _ in range(length):
        values = [sum(powers[-1][(i - d) % N] * p for d, p in steps.items()) for i in V]
        powers.append(values)
    closed = 0
    adjacent = Counter()
    distinct = set()
    times = [(r, s) for s in range(length + 1) for r in range(s)]
    for walk in product(steps, repeat=length):
        if sum(walk) % N:
            continue
        mass = prod(steps[d] for d in walk)
        closed += mass
        path = [0]
        for d in walk:
            path.append((path[-1] + d) % N)
        bad = [(r, s) for r, s in times if (path[r], path[s]) in cycle]
        for t in bad:
            adjacent[t] += mass
        if bad or not any(walk):
            continue
        simple = [0]
        for x in path[1:]:
            if x == simple[-1]:
                continue
            if x == 0:
                break
            if x in simple:
                simple = simple[:simple.index(x) + 1]
            else:
                simple.append(x)
        assert len(simple) >= 2
        move = dict(zip(simple, simple[1:] + [0]))
        assert set(move.items()) <= allowed
        label = [move.get(x, x) for x in V]
        assert set(label) == set(V)
        assert all((label[x], label[y]) not in cycle for x, y in cycle
                   if x in move or y in move)
        distinct.add(tuple(simple))
    assert closed == powers[length][0]
    for r, s in times:
        assert adjacent[r, s] == sum(powers[r][i] * powers[s-r][(j-i) % N]
                                     * powers[length-s][-j % N] for i, j in cycle)
    assert (0, 3, 6) in distinct
    print(f"{len(times)} closed-walk identities, {len(distinct)} distinct rotations")


def margins():
    # Exponents in units of 1/100000. Strict slack absorbs logarithms.
    k, loss, hazard, error, degree = 1, 300, 2000, 5000, 18000
    assert k + 2 * loss < hazard
    assert 4 * k + hazard - degree < -14000 < -2 * error
    assert 3 * k + 2 * loss - degree < -error
    assert 2 * k + hazard - degree < -error
    assert 3 * loss < error
    assert k + hazard + 2 * loss < 100000
    assert k < loss and 5 * k < degree
    assert 256 * 10**5 * 100 < 10**14


if __name__ == "__main__":
    margins()
    one_step(cycle, triangles)
    one_step(triangles, cycle)
    rotations()
