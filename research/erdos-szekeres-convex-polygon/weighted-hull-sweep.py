"""Exact local test for a projection sweep. This does not decide the 21-point case."""
from fractions import Fraction
from itertools import combinations
from functools import cache


# The ordinary points precede the two double anchors. All are written
# as homogeneous triples, in a chart with positive 100*z - x - y.
ordinary = ((-2, 5), (1, 0), (2, -1), (3, 1), (4, 4), (5, 8), (10, 9), (20, 10))
R = range(len(ordinary))
P = tuple((x, y, 1) for x, y in ordinary) + ((0, -1, 0), (-1, 0, 0))
weight = (1,) * len(ordinary) + (2, 2)


@cache
def det(i, j, k):
    x, y, z = P[i]
    u, v, w = P[j]
    a, b, c = P[k]
    return x * (v*c - w*b) - y * (u*c - w*a) + z * (u*b - v*a)


def extreme(i, S):
    # Look for a strict supporting line through i and another vertex.
    for j in S:
        if i != j and len({det(i, j, k) > 0 for k in S if k not in (i, j)}) <= 1:
            return True
    return len(S) <= 1


def chains(order, n, sign):
    return {c for c in combinations(order, n)
            if all(sign * det(i, j, k) > 0 for i, j, k in combinations(c, 3))}


def sweep():
    crossings = sorted(Fraction(u - x, y - v)
                       for (x, y), (u, v) in combinations(ordinary, 2) if y > v)
    assert len(set(crossings)) == len(crossings)
    assert crossings[0] == Fraction(3, 5)
    assert Fraction(1) in crossings
    cuts = [Fraction(0), *crossings, crossings[-1] + 1]
    expected = [
        (Fraction(0), "01234567", 6, 1, 0, 0),
        (Fraction(3, 5), "10234567", 2, 0, 1, 0),
        (Fraction(2, 3), "12034567", 1, 0, 2, 0),
        (Fraction(1), "21034567", 0, 0, 7, 1),
        (Fraction(5, 4), "21304567", 0, 0, 8, 1),
        (Fraction(6), "21340567", 0, 0, 9, 1),
    ]
    observed = []
    both = []
    for a, b in zip(cuts, cuts[1:]):
        t = (a + b) / 2
        order = sorted(R, key=lambda i: P[i][0] + t * P[i][1])
        cup5, cup6 = [chains(order, n, 1) for n in (5, 6)]
        cap5, cap6 = [chains(order, n, -1) for n in (5, 6)]
        observed.append((a, ''.join(map(str, order)), len(cup5), len(cup6),
                         len(cap5), len(cap6)))
        assert (cap5 or cup6) and (cup5 or cap6)
        if cup5 and cap5:
            both.append(a)
        if a == 0:
            assert tuple(range(6)) in cup6 and not cap5
            assert all(c[:2] == (0, 1) for c in cup6)
        else:
            assert (1, 0, 5, 6, 7) in cap5
            if a == Fraction(3, 5):
                assert not cup6
            if a < 1:
                assert (1, 2, 3, 4, 5) in cup5
            else:
                assert (2, 1, 0, 5, 6, 7) in cap6
        print('after', a, 'order', *order, 'cups 5/6', len(cup5), len(cup6),
              'caps 5/6', len(cap5), len(cap6))
    assert observed == expected
    assert both == [Fraction(3, 5), Fraction(2, 3)]


def check():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    assert all(100*z - x - y > 0 for x, y, z in P)
    assert all(det(*s) != 0 for s in combinations(range(len(P)), 3))
    assert all(det(8, 9, k) < 0 for k in R)
    count = 0
    capacity = 0
    for size in range(len(P) + 1):
        for s in combinations(range(len(P)), size):
            count += 1
            if all(extreme(i, s) for i in s):
                capacity = max(capacity, sum(weight[i] for i in s))
    assert count == 1024 and capacity == 6
    print('subsets', count, 'maximum convex weight', capacity)
    sweep()


if __name__ == '__main__':
    check()
