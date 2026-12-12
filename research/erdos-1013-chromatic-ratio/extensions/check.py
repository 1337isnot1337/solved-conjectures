"""Finite tests for independent test families and the Hall criterion."""

from collections import Counter
from itertools import combinations, product


def cycle_colorings():
    return [f for f in product(range(3), repeat=5)
            if all(f[v] != f[v - 1] for v in range(5))]


def cycle_test():
    # Three disjoint pentagons. A test chooses one independent pair per cycle.
    pairs = [(i, (i + 2) % 5) for i in range(5)]
    colorings = cycle_colorings()
    missed = []
    for f in colorings:
        missed.append([sum(c not in (f[i], f[j]) for i, j in pairs) for c in range(3)])
    worst = 0
    for m1, m2, m3 in product(missed, repeat=3):
        counts = sorted(a * b * c for a, b, c in zip(m1, m2, m3))
        worst = max(worst, counts[1])
    assert worst == 12
    # On a fourth pentagon use each of the 125 tests once, selecting a vertex
    # according to the first pair index. Each base vertex has 25 shadows.
    minimum = 125
    for f in colorings:
        for a, b in combinations(range(3), 2):
            allowed = {a, b}
            witnesses = sum(set(range(3)) - {f[i - 1], f[(i + 1) % 5]} <= allowed
                            for i in range(5))
            minimum = min(minimum, 25 * witnesses)
    assert minimum > 2 * worst
    return len(colorings) ** 3, worst, minimum


def hall_test():
    # Require two colors of load at least two in EVERY choice from the lists.
    available = [c for t in range(1, 4) for c in combinations(range(3), t)]
    lists_checked = passed = 0
    for lists in product(available, repeat=5):
        direct = all(sum(v >= 2 for v in Counter(values).values()) >= 2
                     for values in product(*lists))
        by_subsets = all(
            any(sum(set(row) <= set(u) for row in lists) > len(u)
                for u in ((i,), (j,), (i, j)))
            for i, j in combinations(range(3), 2)
        )
        assert direct == by_subsets
        lists_checked += 1
        passed += direct
    assert 0 < passed < lists_checked
    return lists_checked, passed


if __name__ == "__main__":
    print("Pentagon colorings, second miss count, minimum witnesses:", cycle_test())
    print("List systems checked and passing:", hall_test())
