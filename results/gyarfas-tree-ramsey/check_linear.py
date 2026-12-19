"""Finite cross-checks for LINEAR.md. Run with Python 3, assertions enabled."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations


def subsets(items):
    for size in range(len(items) + 1):
        for sub in combinations(items, size):
            yield frozenset(sub)


def check_arcs(n):
    # All subsets of the still available simple directed arcs can arrive at a
    # stage. Break cycle and sink ties deterministically in this finite test.
    vertices = tuple(range(n))
    cycles = []
    for length in range(2, n + 1):
        for perm in permutations(vertices, length):
            if perm[0] == min(perm):
                cycles.append(frozenset(zip(perm, perm[1:] + perm[:1])))

    @cache
    def visit(free, arcs, moved):
        if not free:
            return 1, 0
        schedules = transfers = 0
        possible = frozenset(permutations(free, 2))
        for batch in subsets(possible - arcs):
            seen = arcs | batch
            charged = moved
            count = 0
            for cycle in cycles:
                if cycle <= (possible & seen) - charged:
                    charged |= cycle
                    count += 1
            issued = Counter(x for x, y in seen)
            bills = Counter(y if (x, y) in charged else x for x, y in seen)
            assert issued == bills
            tails = {x for x, y in (seen & possible) - charged}
            sink = min(free - tails)
            incoming = {(x, y) for x, y in seen if y == sink and x not in free}
            assert incoming <= charged and len(incoming) <= issued[sink]
            earlier = {x for x, y in incoming}
            earlier.update(y for x, y in seen if x == sink and y not in free)
            assert len(earlier) <= 2 * issued[sink]
            paths, steps = visit(free - {sink}, seen, charged)
            schedules += paths
            transfers += steps + count * paths
        return schedules, transfers

    return visit(frozenset(vertices), frozenset(), frozenset())


def partitions(total, least=1):
    if total == 0:
        yield ()
    for x in range(least, total + 1):
        for tail in partitions(total - x, x):
            yield (x,) + tail


def check_sizes():
    # Use the separate prefix, free-vertex and pair costs before simplification.
    count = 0
    for k in range(2, 15):
        for b in range(1, k):
            records = 16 * b * k**2

            def bound(j):
                return Fraction(j * (k + j), records * k)

            for s in range(1, k + 1):
                for children in partitions(s - 1):
                    risk = sum((Fraction(i, 8 * k**2) + b * bound(i)
                                for i in children), Fraction(0))
                    risk += sum(2 * b * (i * bound(j) + j * bound(i))
                                for i, j in combinations(children, 2))
                    assert risk <= Fraction(1, 4)
                    expected = Fraction(1, records) + sum(map(bound, children)) / (1 - risk)
                    assert expected <= bound(s)
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in (2, 3, 4):
        schedules, moves = check_arcs(n)
        print(n, "vertices,", schedules, "schedules,", moves, "cycle transfers")
    print(check_sizes(), "child-size tests")
