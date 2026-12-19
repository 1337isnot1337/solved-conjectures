"""Finite illustrations of the two strictness arguments in PROOF.md. Python 3."""

from itertools import combinations, product


def arc_test():
    # Two fibres on a circular grid. An interval of k cells with free endpoints
    # has minimal expansion k-1. Exclude saturation and the singleton gap.
    cases = 0
    for n in range(3, 9):
        sets = [set(j for j in range(n) if mask >> j & 1) for mask in range(1 << n)]
        intervals = {
            frozenset((start + j) % n for j in range(size))
            for size in range(1, n)
            for start in range(n)
        }
        for k in range(2, n):
            cost = [len({(t - x) % n for t in range(k) for x in d}) for d in sets]
            for a, b in product(range(len(sets)), repeat=2):
                size = len(sets[a]) + len(sets[b])
                if size == 0 or size + k - 1 >= n:
                    continue
                cases += 1
                fits = cost[a] + cost[b] <= size + k - 1
                one_interval = (not a or not b) and frozenset(sets[a] | sets[b]) in intervals
                assert fits == one_interval, (n, k, a, b)
    return cases


def deficit_test():
    # The deficit vector has sum one. Enumerate it in units of 1/n.
    cases = 0
    for n in range(2, 13):
        for h in range(2, 6):
            for bars in combinations(range(1, n + h), h - 1):
                cuts = (0, *bars, n + h)
                gaps = [b - a - 1 for a, b in zip(cuts, cuts[1:])]
                for u in range(1, n):
                    cases += 1
                    charge = sum(min(u, gap) for gap in gaps)
                    assert (charge <= u) == (n in gaps), (gaps, u)
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"Checked {arc_test()} pairs of phase sets and {deficit_test()} truncated deficits.")
