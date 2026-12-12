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
    if 9 * gap > second:
        return {}
    stats['within ratio'] += 1
    middle = {d for d in mult if gap <= d and (top - d) ** 2 >= 4 * second * gap}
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
        for members in slots.values():
            assert len(members) <= 2
            if len(members) == 2:
                y, z = sorted(members, key=lambda v: -dot(x, t, v))
                assert y in leaves and z in diameter and z in witnesses[leaves[y]]
                incidences[y, z].add(x)
                stats['doubled sides'] += 1
    for centers in incidences.values():
        assert len(centers) <= 2
        if len(centers) == 2:
            assert len(centers & diameter) == 1
            stats['two centers'] += 1
    sub = Counter(dist2(x, y) for x, y in combinations(active, 2))
    n = len(points)
    assert sum(max(0, sub[d] - len(active)) for d in middle) <= budget
    if not middle:
        stats['empty interval'] += 1
        short = max(d for d in mult if d < gap)
        assert mult[short] <= n
    if len(active) == n and not leaves:
        stats['theorem'] += 1
        assert all(mult[d] <= n for d in middle)
        assert sum(v <= n for v in mult.values()) >= 2
    return incidences


def main():
    stats = Counter()
    y, z, w, t, x, other = (-13, 0), (13, 0), (-493, 360), (-480, -60), (0, 300), (0, 334)
    example = (y, z, w, t, x, other)
    assert check(example, stats)[y, z] == {x, other}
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


if __name__ == '__main__':
    main()
