"""Exact tests of the two-list decomposition in TRACE-NORM.md."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from check import walks


def check_lists(g):
    n = len(g)
    paths = defaultdict(list)
    left, right = Counter(), Counter()
    defect = {}
    for x in g:
        short = Counter(p[-1] for i in range(3) for p in walks(g, (x,), i))
        assert max(short.values()) == 1
        for _, a, b, y in walks(g, (x,), 3):
            paths[x, y].append((a, b))
        for y in g:
            defect[x, y] = len(paths[x, y]) + short[y] - 1
            assert defect[x, y] >= 0
            if len(paths[x, y]) >= 2:
                for a, b in paths[x, y]:
                    left[x, a] += 1
                    right[x, a, b] += 1

    f = max(sum(defect[x, y] for y in g) for x in g)
    charges = kept = reversals = 0
    for t in range(1, max(map(len, paths.values())) + 2):
        count = Counter()
        for a in g:
            L = [x for x in g[a] if left[a, x] >= t*t]
            R = [(b, y) for b in g[a] for y in g[b] - {a} if right[a, b, y] >= t]
            assert len(set(y for b, y in R)) == len(R)
            assert len(L)*t*t <= 2*f and len(R)*t <= 2*f
            for x, (b, y) in product(L, R):
                if x == b:
                    reversals += 1
                else:
                    assert (a, b) in paths[x, y]
                    count[x, y] += 1
        assert sum(count.values()) * t**3 <= 4*n*f*f
        low = sum(len(ps)*(len(ps)-1) for ps in paths.values() if len(ps) <= t)
        miss2 = used = 0
        for (x, y), ps in paths.items():
            w = len(ps)
            assert count[x, y] <= w
            if w >= 2:
                miss2 += (w-count[x, y])**2
            if w > 2*t:
                for a, b in ps:
                    assert right[a, b, y] >= t
                    if left[a, x] >= t*t:
                        kept += 1
                        continue
                    lows = [i for i, j in ps if i != a and len(paths[b, i]) <= t]
                    assert len(lows) >= w-t
                    used += len(lows)
        charges += used
        assert used <= low <= t*n*f and miss2 <= 6*t*n*f
        error = sum((e-count[p])**2 for p, e in defect.items())
        assert t**3*error <= (6*t+1)*n*f*t**3 + 4*n*f*f
    return charges, kept, reversals


def maximal(n, seed):
    """Adding any remaining edge would create a triangle or quadrangle."""
    g = {i: set() for i in range(n)}
    edges = list(combinations(g, 2))
    Random(seed).shuffle(edges)
    for x, y in edges:
        if not any(p[-1] == y for k in (2, 3) for p in walks(g, (x,), k)):
            g[x].add(y)
            g[y].add(x)
    return g


def theta(k):
    g = {i: set() for i in range(2*k+2)}
    for a in range(2, 2*k+2, 2):
        for x, y in [(0, a), (a, a+1), (a+1, 1)]:
            g[x].add(y)
            g[y].add(x)
    return g


if __name__ == "__main__":
    tests = [maximal(n, i) for n in (7, 12, 22, 35) for i in range(8)]
    tests.extend(theta(k) for k in range(3, 14))
    # A cyclic difference set for the projective plane of order five.
    plane = {i: set() for i in range(62)}
    for i, j in product(range(31), (0, 1, 3, 8, 12, 18)):
        v = 31+(i+j) % 31
        plane[i].add(v)
        plane[v].add(i)
    tests.append(plane)
    totals = list(map(sum, zip(*(check_lists(g) for g in tests))))
    assert min(totals) > 0
    print(len(tests), "graphs, charges / retained high paths / reversals", totals)
