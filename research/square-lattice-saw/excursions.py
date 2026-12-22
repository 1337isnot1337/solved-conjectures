"""Small exhaustive tests for the displacement cuts in EXCURSIONS.md."""

from collections import Counter
from itertools import accumulate, product

from check import walks


def cuts(x, h):
    """Return interior cuts and the disjoint edges charged for their cost."""
    visits = [0]
    for t, value in enumerate(x):
        if abs(value - x[visits[-1]]) == h:
            visits.append(t)

    keep = {0, len(x) - 1}
    for j, t in enumerate(visits[1:], start=1):
        sign = 1 if x[t] > x[visits[j - 1]] else -1

        def height(i):
            return sign * x[i]

        u = visits[j + 1] if j + 1 < len(visits) else len(x) - 1
        if j + 1 < len(visits) and height(u) > height(t):
            q = min(range(t, u + 1), key=height)
            keep.add(q)
            u = q
        keep.add(max(range(t, u + 1), key=height))

    keep = sorted(keep)
    legs = list(zip(visits, visits[1:]))
    assert len(keep) - 2 <= 2 * len(legs)
    for i, j in legs:
        assert abs(x[i] - x[j]) == h and j - i >= h
    for i, j in zip(keep, keep[1:]):
        lo, hi = min(x[i:j + 1]), max(x[i:j + 1])
        assert hi - lo <= 3 * h
        assert i == 0 or x[i] in (lo, hi)
        assert j == len(x) - 1 or x[j] in (lo, hi)
    return keep, legs


def ranges(path):
    return [max(axis) - min(axis) for axis in zip(*path)]


def audit(path, h):
    n, d = len(path) - 1, len(path[0])
    boundaries = [0, n]
    charges = []
    for axis in range(d):
        refined = [0]
        legs = []
        for i, j in zip(boundaries, boundaries[1:]):
            times, local = cuts([p[axis] for p in path[i:j + 1]], h)
            refined.extend(i + a for a in times[1:])
            legs.extend((i + a, i + b) for a, b in local)
        assert all(j <= k for (_, j), (k, _) in zip(legs, legs[1:]))
        charges.append(legs)
        boundaries = refined

    def extreme(piece, p):
        return any(a in (min(row), max(row)) for a, row in zip(p, zip(*piece)))

    for i, j in zip(boundaries, boundaries[1:]):
        assert i < j
        piece = path[i:j + 1]
        assert max(ranges(piece)) <= 3 * h
        assert i == 0 or extreme(piece, piece[0])
        assert j == n or extreme(piece, piece[-1])

    assert len(boundaries) - 2 <= 2 * sum(map(len, charges))
    for t in range(1, h + 1):
        sums = [0] * d
        for u in range(0, n, t):
            v = min(n, u + t)
            for a, span in enumerate(ranges(path[u:v + 1])):
                touches = [(max(i, u), min(j, v)) for i, j in charges[a] if i < v and j > u]
                assert len(touches) <= 2
                assert sum(abs(path[j][a] - path[i][a]) for i, j in touches) <= 2 * span
                sums[a] += span
        for a in range(d):
            assert h * len(charges[a]) <= 2 * sums[a]
        assert h * (len(boundaries) - 2) <= 4 * sum(sums)
    return len(boundaries) - 2


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    counts = Counter()
    for increments in product((-1, 0, 1), repeat=8):
        x = list(accumulate(increments, initial=0))
        for h in (1, 2, 3):
            cuts(x, h)
            counts["one-dimensional"] += 1
    for path in walks((0, 0), limit=7):
        for h in (1, 2, 3):
            audit(path, h)
            counts["planar"] += 1
    steps = tuple(tuple(s if a == b else 0 for b in range(3))
                  for a in range(3) for s in (-1, 1))
    for increments in product(steps, repeat=4):
        path = [(0, 0, 0)]
        for step in increments:
            path.append(tuple(x + y for x, y in zip(path[-1], step)))
        for h in (1, 2):
            audit(path, h)
            counts["three-dimensional"] += 1
    # Long oscillations and several nontrivial same-direction pairs in one walk.
    steps2 = (1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1)
    zigzag = list(accumulate(steps2 * 20, initial=0))
    assert audit([(x,) for x in zigzag], 3) > 40
    assert counts == {"one-dimensional": 19683, "planar": 6516, "three-dimensional": 2592}
    print(dict(counts), "and a 300-step zigzag passed")


if __name__ == "__main__":
    main()
