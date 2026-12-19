"""Small exact checks for the box and random grid arguments. Python 3.12."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

STEPS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def walks(p, side=None, limit=None):
    """All prefixes in a square, or all walks of exactly limit steps in Z²."""
    path = [p]
    used = {p}

    def extend():
        if limit is None or len(path) == limit + 1:
            yield tuple(path)
            if limit is not None:
                return
        x, y = path[-1]
        for dx, dy in STEPS:
            v = (x + dx, y + dy)
            if v in used or (side and not (0 <= min(v) and max(v) < side)):
                continue
            path.append(v)
            used.add(v)
            yield from extend()
            used.remove(v)
            path.pop()

    yield from extend()


def bridge(path):
    return all(path[0][0] <= x <= path[-1][0] for x, _ in path)


def check_corners(w):
    families = defaultdict(set)
    splits = 0
    for a in range(w):
        for path in walks((0, a), w):
            b, y = path[-1]
            if y:
                continue
            height = max(x for x, _ in path)
            if height > 2 * b:
                j = next(i for i, v in enumerate(path) if v[0] == height)
                assert j > 0 and bridge(path[:j + 1])
                path = tuple((height - x, y) for x, y in path[j:])
                splits += 1
            assert max(x for x, _ in path) <= 2 * path[-1][0]
            families[path[0], path[-1]].add(path)

    pairs = 0
    for (p, (b, _)), family in families.items():
        def turn(path):
            return tuple((2 * b - x, -1 - y) for x, y in reversed(path))

        for first, second in product(family, repeat=2):
            joined = first + turn(second)
            assert bridge(joined) and len(joined) == len(set(joined))
            assert joined[0] == p and joined[-1] == (2 * b, -1 - p[1])
            assert all(0 <= x < 2 * w and -w <= y < w for x, y in joined)
            cuts = [i for i, (u, v) in enumerate(zip(joined, joined[1:]), 1)
                    if (u[1] >= 0) != (v[1] >= 0)]
            assert cuts == [len(first)]
            assert joined[:cuts[0]] == first and turn(joined[cuts[0]:]) == second
            pairs += 1
    print(f"side {w}, {splits} splits, {pairs} ordered gluing tests")


def grid_test(w, n):
    totals = Counter()
    for path in walks((0, 0), limit=n):
        totals["walks"] += 1
        cuts = 0
        for a, b in product(range(w), repeat=2):
            cells = [((x + a) // w, (y + b) // w) for x, y in path]
            edges = [i for i in range(n) if cells[i] != cells[i + 1]]
            cuts += len(edges)
            totals["consecutive"] += sum(v == u + 1 for u, v in zip(edges, edges[1:]))
            for t in (1, 2, 3, 6):
                marks = [u for u, v in zip(edges, edges[1:]) if v - u - 1 >= t]
                assert len(set(u // t for u in marks)) == len(marks)
                totals[t] += len(marks)
        assert cuts == w * n
        for t in (1, 2, 3, 6):
            ranges = sum(max(axis) - min(axis) for j in range(0, n, t)
                         for axis in zip(*path[j:j + t + 1]))
            assert totals.pop(t) <= w * ranges
    assert totals["walks"] == 780 and totals["consecutive"] > 0
    print(f"period {w}, {totals['walks']} walks, {totals['consecutive']} adjacent cuts")


def lower_test():
    # Root bounds for b_2. By symmetry it suffices to use the first axis.
    coefficients = defaultdict(Counter)
    for p in product(range(4), repeat=2):
        for path in walks(p, 4):
            if bridge(path):
                coefficients[p, path[-1]][len(path)] += 1

    def allowed(rate):
        return all(sum(c * rate ** (-k) for k, c in poly.items()) <= 1
                   for poly in coefficients.values())

    lo, hi = 10**6, 3 * 10**6
    assert not allowed(Fraction(lo, 10**6)) and allowed(Fraction(hi, 10**6))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if allowed(Fraction(mid, 10**6)):
            hi = mid
        else:
            lo = mid
    print(f"{lo}/1000000 < b_2 <= {hi}/1000000")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for side in (2, 3):
        check_corners(side)
        grid_test(side, 6)
    lower_test()
