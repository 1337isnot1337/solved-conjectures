"""Finite checks for the equality cover, the grid insertion and small matching matrices."""

from collections import defaultdict
from itertools import combinations, permutations, product


def equality_cover(size, dim):
    values = range(size)
    vertices = list(product(values, repeat=dim))
    classes = defaultdict(set)
    for x, y in permutations(vertices, 2):
        pattern = tuple((i, j) for i, a in enumerate(x) for j, b in enumerate(y) if a == b)
        classes[pattern, tuple(x[i] for i, _ in pattern)].add((x, y))
    loads = defaultdict(int)
    for (pattern, fixed), pairs in classes.items():
        forced = set(fixed)
        left = {x for x in vertices if tuple(x[i] for i, _ in pattern) == fixed
                and all(x[i] not in forced for i in range(dim) if all(i != a for a, _ in pattern))}
        right = {y for y in vertices if tuple(y[j] for _, j in pattern) == fixed
                 and all(y[j] not in forced for j in range(dim) if all(j != b for _, b in pattern))}
        count = defaultdict(int)
        for bits in product((False, True), repeat=size):
            red = set(i for i in values if bits[i])
            a = {x for x in left if set(x) - forced <= red}
            b = {y for y in right if (set(y) - forced).isdisjoint(red)}
            assert a.isdisjoint(b)
            if a and b:
                for v in a | b:
                    loads[pattern, v] += 1
            for pair in product(a, b):
                count[pair] += 1
        assert set(count) == pairs
        assert min(count.values()) * 4**dim >= 2**size
    assert max(loads.values()) <= 2 * 2**size
    return len(classes), sum(map(len, classes.values()))


def insertions():
    tested = 0
    for k in range(1, 6):
        for m in range(1, 4):
            for bits in product((0, 1), repeat=k*m):
                points = [[a] for a in range(k)]
                for j in range(m):
                    for t, a in enumerate(sorted(range(k), key=lambda i: bits[i*m+j])):
                        points[a].append(t)
                assert points == sorted(points)
                for j in range(m):
                    seq = [bits[a*m+j] for a in sorted(range(k), key=lambda i: points[i][j+1])]
                    assert seq == sorted(seq)
                tested += 1
    return tested


def matching_matrices(n):
    # Square matrices with a full diagonal. Test the density and shattering steps.
    pairs = list(permutations(range(n), 2))
    subsets = [set(u) for k in range(1, n+1) for u in combinations(range(n), k)]
    tested = 0
    for bits in product((0, 1), repeat=len(pairs)):
        rows = [{i} for i in range(n)]
        for (i, j), bit in zip(pairs, bits):
            if bit:
                rows[i].add(j)
        traces = [{frozenset(row & u) for row in rows} for u in subsets]
        induced = max(len(u) for u, tr in zip(subsets, traces)
                      if all(frozenset({a}) in tr for a in u))
        assert 2 * induced * sum(map(len, rows)) >= n*n
        assert all(len(u) <= induced for u, tr in zip(subsets, traces) if len(tr) == 2**len(u))
        tested += 1
    return tested


if __name__ == "__main__":
    for params in [(4, 2), (4, 3), (3, 4)]:
        print("alphabet and dimension", params, "specifications and ordered pairs", equality_cover(*params))
    print("insertion words", insertions())
    print("matching matrices", sum(matching_matrices(n) for n in range(1, 5)))
