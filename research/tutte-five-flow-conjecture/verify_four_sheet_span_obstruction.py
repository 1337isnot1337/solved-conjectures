"""Exact four-sheet and cut checks on the 24-fold Petersen cover."""

from collections import Counter
from itertools import combinations, permutations, product


ROWS = (
    (3, 4, 3, 4, 3, 1, 2, 3, 2, 1, 0, -1, 1, -1, 1),
    (3, 2, 3, 2, 3, 3, 2, 1, 2, 3, 0, 1, -1, 1, -1),
    (3, 2, 3, 2, 3, 3, 2, 1, 2, 3, 0, 1, -1, 1, -1),
    (3, 2, 1, 2, 1, 1, 2, 3, 4, 3, -2, 1, 1, -1, 1),
)
EVEN = (1, 0, 0, 0, 0, -1, -1, -1, 0, 0, -1, 1, 0, 0, 0)
CENTERS = (2, 3, 2, 3, 2) * 2
PERMUTATIONS = list(permutations(range(4)))
TRANSITIONS = ((), (1, 3), (0, 3), (1, 2), ())


def cover():
    edges, columns, constant_columns, rings, matching, quotient = [], [], [], [], [], []
    for label, perm in enumerate(PERMUTATIONS):
        def add(a, b, position):
            constant = tuple(row[position] for row in ROWS)
            reordered = tuple(constant[perm.index(j)] for j in range(4))
            assert sum(reordered) == (10 if position < 10 else 0) + 2 * EVEN[position]
            edges.append((a, b))
            columns.append(reordered)
            constant_columns.append(constant)
            return len(edges) - 1

        for j, cycle in enumerate(((0, 1, 2, 3, 4), (5, 7, 9, 6, 8))):
            ring = []
            for i, a in enumerate(cycle):
                b = cycle[(i + 1) % 5]
                pos = 5 * j + i
                assert all(abs(row[pos] - CENTERS[pos]) == 1 for row in ROWS)
                ring.append(add(10 * label + a, 10 * label + b, pos))
            rings.append(ring)
        for i, transition in enumerate(TRANSITIONS):
            other = list(perm)
            if transition:
                a, b = transition
                other[a], other[b] = other[b], other[a]
            neighbor = PERMUTATIONS.index(tuple(other))
            pos = 10 + i
            edge = add(10 * label + i, 10 * neighbor + 5 + i, pos)
            assert columns[edge] == tuple(ROWS[other.index(j)][pos] for j in range(4))
            if i == 0:
                assert sorted(columns[edge]) == [-2, 0, 0, 0]
            else:
                assert all(abs(x) == 1 for x in columns[edge])
            matching.append(edge)
            quotient.append((2 * label, 2 * neighbor + 1))
    return edges, columns, constant_columns, rings, matching, quotient


def divergence(edges, values, n=240):
    result = [0] * n
    for (a, b), value in zip(edges, values):
        result[a] += value
        result[b] -= value
    return result


def edge_connectivity_from_zero(edges, t):
    cap = [{} for _ in range(48)]
    for a, b in edges:
        cap[a][b] = cap[a].get(b, 0) + 1
        cap[b][a] = cap[b].get(a, 0) + 1
    value = 0
    while True:
        parent, queue = {0: 0}, [0]
        for a in queue:
            for b, capacity in cap[a].items():
                if capacity and b not in parent:
                    queue.append(b)
                    parent[b] = a
            if t in parent:
                break
        if t not in parent:
            return value
        b = t
        while b:
            a = parent[b]
            cap[a][b] -= 1
            cap[b][a] += 1
            b = a
        value += 1


def connected(edges, removed=()):
    adj = [[] for _ in range(48)]
    for a, b in edges:
        if a not in removed and b not in removed:
            adj[a].append(b)
            adj[b].append(a)
    start = next(i for i in range(48) if i not in removed)
    seen, queue = {start}, [start]
    for a in queue:
        for b in adj[a]:
            if b not in seen:
                seen.add(b)
                queue.append(b)
    return len(seen) == 48 - len(removed)


def main():
    edges, columns, constant, rings, matching, quotient = cover()
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges) == 360
    assert Counter(x for edge in edges for x in edge) == Counter({x: 3 for x in range(240)})
    for rows in (columns, constant):
        for sheet in zip(*rows):
            assert not any(divergence(edges, sheet))
    assert not any(divergence(edges, EVEN * 24))
    assert connected([e for j, e in enumerate(quotient) if j % 5])
    assert all(edge_connectivity_from_zero(quotient, t) == 5 for t in range(1, 48))
    assert all(connected(quotient, pair) for pair in combinations(range(48), 2))

    failures = Counter()
    for coeff in product(range(5), repeat=4):
        if next((a for a in coeff if a), 0) != 1:
            continue
        vals = [sum(x * a for x, a in zip(row, coeff)) % 5 for row in columns]
        if any(vals[j] == 0 for j in matching):
            failures['matching'] += 1
        else:
            assert any(len({vals[j] for j in ring}) == 5 for ring in rings)
            failures['ring'] += 1
    assert sum(failures.values()) == 156
    ordinary = [(sum(row) + row[0] + (3 if j % 15 < 5 else 2 if j % 15 < 10 else 0)) % 5
                for j, row in enumerate(constant)]
    assert all(ordinary) and all(x % 5 == 0 for x in divergence(edges, ordinary))
    print('240 cubic vertices, 360 edges, 48 pentagons, 24 one-hot spokes')
    print('47 quotient minimum cuts = 5; all 1128 two-vertex deletions connected')
    print('Failed projective coefficients:', dict(failures))
    print('Same-data constant lift gives a nowhere-zero flow on all 360 edges')


if __name__ == '__main__':
    main()
