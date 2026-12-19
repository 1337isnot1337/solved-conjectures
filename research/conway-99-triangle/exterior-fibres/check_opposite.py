"""Integer cross-check for the opposite-triangle restrictions. No graph search."""

from itertools import combinations, combinations_with_replacement, product
from math import comb


def layers(size, total, centre, top, budget):
    """All histograms, by first distributing entries of positive defect."""
    exceptions = [t for t in range(top + 1) if t not in (centre, centre + 1)]
    for n in range(min(size, budget) + 1):
        for chosen in combinations_with_replacement(exceptions, n):
            cost = sum((j - centre) * (j - centre - 1) // 2 for j in chosen)
            upper = total - sum(chosen) - (size - n) * centre
            lower = size - n - upper
            if cost <= budget and min(upper, lower) >= 0:
                out = [chosen.count(j) for j in range(top + 1)]
                out[centre], out[centre + 1] = lower, upper
                yield cost, tuple(out)


def boundary():
    xs = list(layers(18, 28, 1, 3, 2))
    ps = list(layers(18, 26, 1, 3, 2))
    cs = list(layers(39, 136, 3, 6, 2))
    cases = set()
    for (i, x), (j, p), (k, q), (l, c) in product(xs, ps, ps, cs):
        if p > q or i + j + k + l != 2:
            continue
        sq = 6 * 36 + sum(t * t * n for a in [x, p, q, c] for t, n in enumerate(a))
        assert sq == 864 - 28
        cases.add((x, p, q, c))
    return len(cases)


def graphs(n, low, high):
    """Tiny induced graphs. Check all available common-neighbour bounds."""
    pairs = list(combinations(range(n), 2))
    for m in range((n * low + 1) // 2, min(n * high // 2, len(pairs)) + 1):
        for edges in combinations(pairs, m):
            g = [set() for _ in range(n)]
            for i, j in edges:
                g[i].add(j)
                g[j].add(i)
            degrees = tuple(sorted(map(len, g)))
            if not low <= degrees[0] <= degrees[-1] <= high:
                continue
            if all(len(g[i] & g[j]) + int(i in g[j]) <= 2 for i, j in pairs):
                yield degrees


def feasible(hist):
    z, a, b, c, d, e, f = hist
    if z:
        return hist == (3, 0, 0, 36, 0, 0, 0)
    if a == 1 or f or (e and d + 2 * (e - 1) < 4):
        return False
    if e or a < 4:
        return True
    for neg in set(graphs(a, 1, 2)):
        for pos in set(graphs(d, 2, 6)):
            pairs = 2 * comb(d, 2) - sum(pos) // 2 - sum(comb(k, 2) for k in pos)
            if pairs < a + neg.count(2):
                continue
            if 2 * neg.count(1) > b + (sum(pos) - 2 * d) // 2:
                continue
            if sum(pos) == 2 * d and 0 < b - 2 * neg.count(1) < 3:
                continue
            assert a == 4 and neg == (2,) * 4 and pos == (2,) * 5
            return True
    return False


def independent():
    # For C at m=0 use centre 2. The sum of defects is
    # (324 - 5*108 + 6*39)/2 = 9.
    return sorted(h for cost, h in layers(39, 108, 2, 6, 9) if cost == 9 and feasible(h))


if __name__ == "__main__":
    for m in range(28):
        first = 108 - 2 * m
        last = 108 + 2 * m
        defects = 864 - 2 * m - 6 * 36 - 3 * first + 2 * 54 - 7 * last + 12 * 39
        assert defects == 2 * (72 - 5 * m)
    count, histograms = boundary(), independent()
    assert count == 24 and len(histograms) == 9
    print("m=14 aggregate profiles up to root exchange:", count)
    print("m=0 necessary C histograms:", *histograms, sep="\n")
