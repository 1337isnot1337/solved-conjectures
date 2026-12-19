"""Exhaustive two-point checks and rational arithmetic for the coclique bound."""

from fractions import Fraction as Q
from itertools import combinations, product


def residuals():
    # Delete the closed neighborhoods of the retained h-2 points.
    # Two marked points 0,1 remain, plus their private and common neighbors.
    for a, b, c in product(range(3), repeat=3):
        n = 2 + a + b + c
        first = set(range(2, 2 + a))
        second = set(range(2 + a, 2 + a + b))
        both = set(range(2 + a + b, n))
        fixed = [(0, i) for i in first | both] + [(1, j) for j in second | both]
        free = list(combinations(range(2, n), 2))
        for choices in range(1 << len(free)):
            adj = [set() for _ in range(n)]
            for i, j in fixed + [e for k, e in enumerate(free) if choices >> k & 1]:
                adj[i].add(j)
                adj[j].add(i)
            if any(len(adj[i] & adj[j]) + (j in adj[i]) > 2
                   for i, j in combinations(range(n), 2)):
                continue
            if any(j not in adj[i] and k not in adj[i] and k not in adj[j]
                   for i, j, k in combinations(range(n), 3)):
                continue
            yield adj


def check_pairs():
    count = swaps = 0
    for adj in residuals():
        count += 1
        # Ordered removal i=0 and retained point j=1. Reverse order also
        # occurs in the enumeration, up to relabeling the outside points.
        pi, pj = adj[0] - adj[1], adj[1] - adj[0]
        common = adj[0] & adj[1]
        for x in pi:
            swaps += 1
            after_i = adj[x] - adj[1]
            after_j = adj[1] - adj[x]
            assert after_i == (pi - {x}) | {0}
            assert len(after_j) <= 2
            assert len(after_j) - len(pj) == len(common - adj[x]) - len(pj & adj[x])
            if len(pi) == 2:
                assert not common & adj[x]
            if len(pj) == 2:
                assert after_j == pj - adj[x] and len(pj & adj[x]) <= 1
            elif len(after_j) == 2:
                assert len(pj) == 1
                entering, = after_j - pj
                old, = pj
                assert adj[old] & adj[1] == {entering}
    print(f"{count} labeled pair configurations, {swaps} directed swap tests")


def check_bounds():
    # Outside degree moments, using d^2 = d(d-1) + d.
    for h in range(1, 15):
        twice = 2 * h * (h - 1) - 8 * 14 * h + 18 * (99 - h)
        assert twice == 2 * (h * h - 66 * h + 891)
        assert 3 * 7 - 3 * 2 > h
        inactive_cap = 14
        if h == 14:
            assert 2 * (h - 1) - 14 > 2 * (7 - 2)
            inactive_cap = 11
        for s in range(h + 1):
            for t in range(h - s + 1):
                low = twice // 2 - 4 - 5 * (s + 2 * t) - inactive_cap * (h - s - t)
                assert low >= 5 + 6 * s + t
    for d in range(1, 8):
        assert (d - 3) * (d - 6) <= 10 * (d == 1) + 4 * (d == 2) + 4 * (d == 7)

    beta, v = Q(7, 9), Q(13, 36)
    assert Q(3, 2) - beta == 2 * v and 1 - beta <= 2 * v * v
    bounds = []
    for s in range(15):
        for t in range(15 - s):
            spectral = 3 * s + 4 * v * v * t + (s + 2 * v * t) ** 2 / 9
            assert spectral <= Q(41, 9) * s + Q(3887, 2916) * t
            gain = 5 + 6 * s + t - (1 + beta) * s - spectral
            bounds.append(gain)
    assert min(bounds) == Q(1, 3)
    print(f"{len(bounds)} possible private class counts, minimum drift bound {min(bounds)}")


if __name__ == "__main__":
    check_pairs()
    check_bounds()
