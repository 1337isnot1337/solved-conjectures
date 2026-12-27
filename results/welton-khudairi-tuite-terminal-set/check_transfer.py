"""Finite regression for the graph transfer in the terminal-set disproof.

Use python3 -I -B check_transfer.py. These small graphs test the distance
calculation and witness restriction. They are not the counterexample.
"""

from collections import Counter, deque
from itertools import combinations, product


def check_cells():
    """Ignore multiplicity within a cell, which is a clique."""
    for mask in range(64):
        cells = {j for j in range(6) if mask >> j & 1}
        if any(u // 2 == v // 2 != w // 2
               for u, v in combinations(cells, 2) for w in cells):
            continue
        assert any(i // 2 != j // 2
                   for i, j in combinations(set(range(6)) - cells, 2))


def distances(graph, start):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in dist:
                dist[v] = 1 + dist[u]
                queue.append(v)
    assert len(dist) == len(graph)
    return dist


def check(metric):
    """Use two copies with identical supports, a mixed edge, and a far copy."""
    count = Counter()
    graph = []

    def vertex():
        graph.append(set())
        return len(graph) - 1

    def join(u, v):
        assert u != v
        graph[u].add(v)
        graph[v].add(u)

    pairs = list(combinations(range(3), 2))
    colour = dict(zip(pairs, metric))
    support, blocks, groups = {}, {}, []
    next_index = 0

    def fresh():
        nonlocal next_index
        next_index += 1
        return next_index - 1

    def system(first=None):
        rows = [set(), set(), set()]
        if first:
            rows[0].update(first)
        slots = iter(sorted(rows[0]))
        for a, c in pairs:
            if colour[a, c] == 4:
                continue
            i = next(slots) if first and a == 0 else fresh()
            rows[a].add(i)
            rows[c].add(i)
        for row in rows:
            while len(row) < 4:
                row.add(fresh())
        return rows

    def put(rows):
        points = [vertex() for _ in rows]
        groups.append(points)
        neighbours = {}
        for a, x in enumerate(points):
            support[x] = rows[a]
            for i in sorted(rows[a]):
                same = next((c for c in range(a)
                             if i in rows[c] and colour[c, a] == 2), None)
                for cell in (0, 2):
                    if same is None:
                        v = vertex()
                        blocks[v] = (i, cell)
                    else:
                        v = neighbours[same, i, cell]
                    neighbours[a, i, cell] = v
                    join(x, v)
        return points

    rows = system()
    target = put(rows)
    put(rows)
    private = [min(rows[a] - rows[(a+1) % 3] - rows[(a+2) % 3])
               for a in range(3)]
    mixed_block = fresh()
    mixed = put(system(private + [mixed_block]))[0]
    put(system())
    used = set.union(*rows)
    for i in range(next_index):
        for cell in range(6):
            blocks[vertex()] = (i, cell)
    for u, v in combinations(blocks, 2):
        i, a = blocks[u]
        j, b = blocks[v]
        if i == j and (a == b or a // 2 != b // 2):
            join(u, v)

    # The line graph of a complete graph gives the first two properties
    # required of W. We fix available indices directly in this fixture.
    links = {vertex(): {i, j} for i, j in combinations(range(next_index), 2)}
    for w, indices in links.items():
        for u, (i, _) in blocks.items():
            if i in indices:
                join(u, w)
    for w, v in combinations(links, 2):
        if links[w] & links[v]:
            join(w, v)

    dist = {x: distances(graph, x) for x in support}
    for group in groups:
        for a, c in pairs:
            assert dist[group[a]][group[c]] == colour[a, c]
    for x, y in combinations(support, 2):
        expected = (2 if graph[x] & graph[y] else
                    3 if support[x] & support[y] else 4)
        assert dist[x][y] == expected
    for x, row in support.items():
        for u, (i, _) in blocks.items():
            assert dist[x][u] == (1 if u in graph[x] else 2 if i in row else 3)
        for w, indices in links.items():
            assert dist[x][w] == (2 if row & indices else 3)
    count["point distances"] += len(support) * len(graph)

    # Necessary conditions for selection relative to the protected copy.
    possible = (set(support)
                | {u for u, (i, a) in blocks.items()
                   if i not in used or a not in (0, 2)}
                | {w for w in links if not used & links[w]})
    for x in target:
        d = dist[x]
        assert all(d[u] >= 2 for u in possible - {x})
        for y in possible - {x}:
            for z in graph[y] & possible:
                if z <= y:
                    continue
                if y in support or z in support:
                    point, u = (y, z) if y in support else (z, y)
                    if blocks[u][0] in used or not all(
                            support[point] & row for row in rows):
                        continue
                    if point == mixed:
                        count["mixed edge tests"] += 1
                assert d[y] == d[z]
                count["edge tests"] += 1
        for z in possible:
            if d[z] != 4:
                continue
            assert z in support
            for y in possible:
                if d[y] == 2 and dist[z][y] == 2:
                    assert y in target and z in target
                    count["internal witnesses"] += 1
    assert count["mixed edge tests"] > 0
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_cells()
    total = Counter()
    for values in product((2, 3, 4), repeat=3):
        total.update(check(values))
    assert total["internal witnesses"] == 6
    print("64 cell patterns and 27 labelled three-point metrics passed.")
    for name in sorted(total):
        print(name, total[name])
