"""Check the maximum-average-degree thresholds and physical two-star words."""

from collections import deque
from fractions import Fraction
from itertools import product

from verify_two_forest_terminal_responses import distances, join, multiply


def moore(d):
    return 1 + d * sum((d - 1)**i for i in range(4))


def example():
    identity = (1, 0, 0, 1)
    high = (1, 0, 10, 1)
    left, right = (0, 1, 10, 5), (2, 9, 5, 1)
    group = [identity]
    index = {identity: 0}
    for g in group:
        for h in (high, left, right):
            nxt = multiply(g, h)
            if nxt not in index:
                index[nxt] = len(group)
                group.append(nxt)
    n = len(group)
    assert n == 660
    graph = [set() for _ in range(2*n)]
    first, second = [], []
    for u, g in enumerate(group):
        first.extend([(u, index[multiply(g, high)]), (n+u, u)])
        second.extend([(u, n+index[multiply(g, left)]), (n+index[multiply(g, right)], u)])
    for factor in (first, second):
        # One outgoing edge per vertex certifies the whole induced-set bound.
        assert len(factor) == 2*n and {u for u, _ in factor} == set(range(2*n))
        for u, v in factor:
            assert u != v and v not in graph[u]
            join(graph, u, v)
    assert all(len(row) == (5 if u < n else 3) for u, row in enumerate(graph))
    assert len(distances(graph, 0)) == 2*n
    # Left group multiplication is transitive in each of the two classes.
    for root in (0, n):
        layer = [(root, None)]
        seen = {root}
        for _ in range(4):
            new = []
            for u, parent in layer:
                for v in graph[u] - {parent}:
                    assert v not in seen
                    seen.add(v)
                    new.append((v, u))
            layer = new
    return graph


def stars(graph, overlap):
    augmented = [set(row) for row in graph] + [set(), set()]
    owners = [u for u, row in enumerate(graph) if len(row) == 3]
    groups = []
    for j in range(2):
        root = len(graph) + j
        chosen = []
        if j and overlap:
            chosen.append(groups[0][0])
            join(augmented, root, chosen[0])
        while len(chosen) < 3:
            depth = distances(augmented, root)
            u = next(owner for owner in owners
                     if owner not in chosen and not (j and owner in groups[0])
                     and depth.get(owner, 9) >= 8)
            join(augmented, root, u)
            chosen.append(u)
        assert len(chosen) == 3
        groups.append(chosen)
    return groups[0] + groups[1]


def check_signs(graph, owners):
    pins = [owners.count(u) for u in range(len(graph))]
    degree = list(map(len, graph))
    todo = deque(u for u in range(len(graph)) if degree[u] + pins[u] <= 3)
    removed, order = set(), []
    while todo:
        u = todo.popleft()
        if u in removed:
            continue
        removed.add(u)
        order.append(u)
        for v in graph[u] - removed:
            degree[v] -= 1
            if degree[v] + pins[v] <= 3:
                todo.append(v)
    assert len(order) == len(graph)
    for signs in product((0, 1), repeat=len(owners)):
        outward = [0] * len(graph)
        for u, sign in zip(owners, signs):
            outward[u] += sign
        done = set()
        for u in reversed(order):
            neighbors = sorted(graph[u] - done)
            nfree = len(neighbors) + 5 - len(graph[u]) - pins[u]
            assert nfree >= 2
            take = next(i for i in range(nfree + 1) if outward[u] + i in (1, 4))
            outward[u] += take
            for v in neighbors[take:]:
                outward[v] += 1
            done.add(u)
        assert set(outward) <= {1, 4}
    return 2**len(owners)


if __name__ == '__main__':
    assert moore(Fraction(5, 2)) > 21 and moore(4 - Fraction(6, 22)) > 60
    assert moore(Fraction(16, 5)) == Fraction(38001, 625) > 60
    graph = example()
    for overlap in (False, True):
        owners = stars(graph, overlap)
        assert len(set(owners)) == 6 - int(overlap)
        print(f'{len(graph)} sites, average degree four, {int(overlap)} shared owner: {check_signs(graph, owners)} assignments.')
