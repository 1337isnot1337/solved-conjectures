"""Integer-coordinate checks for the two-longest-length reduction.

Run directly with Python 3. All comparisons use integers, including the
endpoints of the interval of lengths. No external packages are needed.
"""

from collections import Counter, defaultdict
from itertools import combinations


def dist2(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def dot(a, b, c):
    return sum((u - x) * (v - x) for x, u, v in zip(a, b, c))


def side(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1])
            - (b[1] - a[1]) * (c[0] - a[0])) >= 0


def check(points, stats):
    stats['sets'] += 1
    mult = Counter(dist2(x, y) for x, y in combinations(points, 2))
    top, second = sorted(mult, reverse=True)[:2]
    gap = top - second
    if 25 * gap <= 4 * second:
        stats['within ratio'] += 1
    interval = {d for d in mult if d * second >= (d + gap) ** 2}
    middle = {d for d in interval if d >= gap}
    far = {x: max(dist2(x, y) for y in points) for x in points}
    active = {x for x in points if far[x] >= second}
    diameter = {x for x in active if far[x] == top}
    witnesses = {x: sorted(y for y in points if dist2(x, y) == far[x])
                 for x in active}
    leaves = {x: w[0] for x, w in witnesses.items()
              if x not in diameter and len(w) == 1 and w[0] in diameter}
    budget = sum(len(witnesses[w]) for w in leaves.values())
    incidences = defaultdict(set)
    for x in active:
        slots = defaultdict(list)
        t = witnesses[x][0]
        for y in active:
            d = dist2(x, y)
            if d in middle:
                assert dot(x, t, y) >= 0
                slots[d, side(x, t, y)].append(y)
        for (d, _), members in slots.items():
            assert len(members) <= 2
            if len(members) == 2:
                y, z = sorted(members, key=lambda v: -dot(x, t, v))
                assert y in leaves and z in diameter and z in witnesses[leaves[y]]
                if 16*gap <= 3*second and 49*second <= 400*d <= 196*second:
                    assert dist2(y, z)*second < 16*gap*gap
                    stats['narrow interval doubles'] += 1
                incidences[y, z].add(x)
                stats['doubled sides'] += 1
    for centers in incidences.values():
        assert len(centers) <= 2
        if len(centers) == 2:
            assert len(centers & diameter) == 1
            stats['two centers'] += 1
    sub = Counter(dist2(x, y) for x, y in combinations(active, 2))
    # In the enlarged interval, test every choice of farthest point.
    collisions = defaultdict(set)
    for x in active:
        for t in witnesses[x]:
            slots = defaultdict(list)
            for y in active:
                d = dist2(x, y)
                if d in interval:
                    slots[d, side(x, t, y)].append(y)
            for (d, _), members in slots.items():
                assert len(members) <= 2
                if len(members) == 2:
                    y, z = sorted(members, key=lambda v: -dot(x, t, v))
                    assert y in leaves and z in diameter and z in witnesses[leaves[y]]
                    assert dist2(y, z) < d
                    collisions[y, z].add(x)
                    stats['extended doubles with axis'] += 1
                    if d < gap:
                        stats['sub-root doubles with axis'] += 1
                    if dot(x, t, z) < 0:
                        stats['obtuse outer direction'] += 1
    assert all(len(xs) <= 4 for xs in collisions.values())
    assert sum(max(0, sub[d] - len(active)) for d in interval) <= 2 * budget
    if min(sub) in interval:
        assert sub[min(sub)] <= len(active)
        stats['active minimum in interval'] += 1
    n = len(points)
    assert sum(max(0, sub[d] - len(active)) for d in middle) <= budget
    if 25*gap <= 4*second and not middle:
        stats['empty interval'] += 1
        short = max(d for d in mult if d < gap)
        assert mult[short] <= n
    least = min(mult)
    if gap > least and (gap - least)**2 > 4*least*second:
        classes = len({tuple(witnesses[x]) for x in diameter})
        assert mult[least] <= n + 2*(n - len(active)) + 4 - classes
        stats['neighbor classes'] += 1
    if len(active) == n:
        if 9 * gap <= 2 * second:
            # a >= b if a is in the interval or at least 1/2.
            if least in interval or 4 * least >= second or not leaves:
                assert sum(v <= n for v in mult.values()) >= 2
                stats['extended criterion'] += 1
        if (gap > least and (gap - least)**2 > 4*least*second):
            stats['below gap'] += 1
            assert mult[least] <= n
        if least * second >= 16*gap**2:
            stats['separated'] += 1
            assert sum(v <= n for v in mult.values()) >= 2
    if 25*gap <= 4*second and len(active) == n and not leaves:
        stats['theorem'] += 1
        assert all(mult[d] <= n for d in middle)
        assert sum(v <= n for v in mult.values()) >= 2
    return incidences


def main():
    stats = Counter()
    y, z, w, t, x, other = (-13, 0), (13, 0), (-493, 360), (-480, -60), (0, 300), (0, 334)
    example = (y, z, w, t, x, other)
    assert check(example, stats)[y, z] == {x, other}
    smaller = ((-25, 0), (25, 0), (-1881, 1392), (-1856, -232),
               (0, 1160), (0, 1226))
    assert check(smaller, stats)[smaller[:2]] == set(smaller[-2:])
    check(((0, 0), (10001, 0), (9999, 200), (9750, 0), (9360, 2730)), stats)
    assert stats['below gap'] and stats['narrow interval doubles'] >= 2
    # Take all subsets of a circle and a set with extra interior sites.
    circle = tuple((x, y) for x in range(-5, 6) for y in range(-5, 6)
                   if x*x + y*y == 25)
    extra = ((-12, 0), (0, 290), (-35, 331), (-455, 12), (-424, 270))
    for ambient in (circle, example + extra):
        for k in range(5, len(ambient) + 1):
            for points in combinations(ambient, k):
                check(points, stats)
    # Two tight clusters on the line give the gap alternative.
    check(((0, 0), (1, 0), (2, 0), (29, 0), (30, 0)), stats)
    print(dict(sorted(stats.items())))
    # Additional examples in the part of the interval below the old cutoff.
    extended = Counter()
    check((y, z, w, (-480, -220), (0, 140)), extended)
    check(((-1, 0), (1, 0), (-34, 44), (-55, 5), (0, 5)), extended)
    check(((-1, 0), (1, 0), (-60, 0), (0, 11), (-12, 0)), extended)
    assert extended['obtuse outer direction'] >= 1
    assert extended['sub-root doubles with axis'] >= 3
    print('Additional examples', dict(sorted(extended.items())))


if __name__ == '__main__':
    main()
