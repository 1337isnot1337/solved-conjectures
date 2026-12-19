"""Finite tests for tour.md. Run with Python 3, without -O."""

from itertools import combinations, permutations, pairwise
from collections import Counter


def reaches(n, edges):
    reach = set(edges)
    for k in range(n):
        for i in range(k):
            if (i, k) in reach:
                reach.update((i, j) for j in range(k + 1, n) if (k, j) in reach)
    return reach


def semi_transitive(edges, reach):
    # Every pair lying consecutively or farther apart on a path
    # between the ends of an arc must itself be joined.
    return all((x, y) in edges
               for a, b in edges for x, y in reach
               if (a == x or (a, x) in reach)
               and (b == y or (y, b) in reach))


def check(n, edges, reach, order):
    vertices = range(n)
    h = [[0 if v == x or (v, x) in reach else
          2 if (x, v) in reach and (x, v) not in edges else 1
          for x in vertices] for v in vertices]

    def legal(row):
        return all(0 <= row[x] - row[y] <= 1 for x, y in edges)

    assert all(legal(row) for row in h)
    shift = 0
    row = h[order[0]].copy()
    word = []
    for u, v in pairwise(order + order[:1]):
        drop = max(x - y for x, y in zip(h[u], h[v]))
        assert drop == (0 if (u, v) in reach else
                        2 if (v, u) in reach and (v, u) not in edges else 1)
        shift += drop
        end = [x + shift for x in h[v]]
        while row != end:
            for x in vertices:
                if row[x] < end[x]:
                    row[x] += 1
                    if legal(row):
                        word.append(x)
                        break
                    row[x] -= 1
            else:
                raise AssertionError('stuck')
    assert shift > 0 and Counter(word) == {i: shift for i in vertices}
    for a, b in combinations(vertices, 2):
        projection = (x for x in word if x == a or x == b)
        assert all(x != y for x, y in pairwise(projection)) == ((a, b) in edges)
    return shift


def test(n, edges, reach, order):
    f = check(n, edges, reach, order)
    r = check(n, edges, reach, order[::-1])
    b = sum(tuple(sorted(pair)) in edges for pair in pairwise(order + order[:1]))
    assert f + r == 2 * n - b
    return min(f, r)


def main():
    for n in range(2, 6):
        arcs = list(combinations(range(n), 2))
        checked = tours = 0
        for mask in range(1 << len(arcs)):
            edges = {a for i, a in enumerate(arcs) if mask >> i & 1}
            reach = reaches(n, edges)
            if not semi_transitive(edges, reach):
                continue
            checked += 1
            for rest in permutations(range(1, n)):
                if rest[0] > rest[-1]:
                    continue  # test() checks the reverse too
                test(n, edges, reach, (0,) + rest)
                tours += 1
        print(f'{n} vertices, {checked} orientations, {tours} pairs of traversals')
    # Crown on two parts of size m, with an additional source.
    for m in range(3, 13):
        n = 2 * m + 1
        edges = {(0, j) for j in range(1, n)}
        edges.update((i, m + j) for i in range(1, m + 1)
                     for j in range(1, m + 1) if i != j)
        reach = reaches(n, edges)
        assert semi_transitive(edges, reach)
        order = (0,) + tuple(x for i in range(m)
                             for x in (1 + i, m + 1 + (i + 2) % m))
        assert test(n, edges, reach, order) == m
    print('10 apex crowns attained the sharp odd bound')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    main()
