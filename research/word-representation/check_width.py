"""Check the construction in width.md for every antichain through order five."""

from collections import Counter
from itertools import combinations
from check_tours import reaches, semi_transitive


def construct(n, edges, reach, group):
    vertices = range(n)
    outside = [v for v in vertices if v not in group]
    if not outside:
        return list(vertices) + list(reversed(vertices))
    cost = [[0 if x == y or (x, y) in reach else
             2 if (y, x) in reach and (y, x) not in edges else 1
             for y in vertices] for x in vertices]
    start = cost[outside[0]]
    states = [start]

    def move(end, order=()):
        current = states[-1].copy()
        queue = list(order)
        while current != end:
            for x in vertices:
                if current[x] >= end[x]:
                    continue
                if queue and x in group and x != queue[0]:
                    continue
                if all(y == x or current[x] < current[y] + cost[y][x]
                       for y in vertices):
                    if queue and x == queue[0]:
                        queue.pop(0)
                    current[x] += 1
                    states.append(current.copy())
                    break
            else:
                raise AssertionError('no admissible increment')
        assert not queue

    k = 0
    for u, v in zip(outside, outside[1:] + outside[:1]):
        move([k + 2 - cost[z][u] for z in vertices])
        k += 2 - cost[v][u]
        move([k + x for x in cost[v]])
    assert 2 <= k <= len(outside) + 1
    i = next(i for i, row in enumerate(states)
             if len({row[x] for x in group}) == 1)
    states = states[i:] + [[x + k for x in row] for row in states[1:i+1]]

    def word():
        return [next(x for x in vertices if a[x] != b[x])
                for a, b in zip(states, states[1:])]

    perm = [x for x in word() if x in group][:len(group)]
    assert set(perm) == group
    move([x + 1 for x in states[-1]], reversed(perm))
    return word()


def main():
    for n in range(2, 6):
        arcs = list(combinations(range(n), 2))
        count = 0
        for mask in range(1 << len(arcs)):
            edges = {e for i, e in enumerate(arcs) if mask >> i & 1}
            reach = reaches(n, edges)
            if not semi_transitive(edges, reach):
                continue
            for b in range(1, 1 << n):
                group = {i for i in range(n) if b >> i & 1}
                if any(x in group and y in group for x, y in reach):
                    continue
                word = construct(n, edges, reach, group)
                k = len(word) // n
                assert k <= n - len(group) + 2
                assert Counter(word) == {i: k for i in range(n)}
                for a, c in arcs:
                    pair = [x for x in word if x == a or x == c]
                    assert all(i != j for i, j in zip(pair, pair[1:])) == ((a, c) in edges)
                count += 1
        print(f'{n} vertices, {count} antichain constructions')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    main()
