"""Finite examples for ENDPOINT-ROTATIONS.md. Standard library only."""

from collections import Counter
from itertools import combinations


def graph(order, edges):
    neighbors = [set() for _ in range(order)]
    for u, v in edges:
        assert 0 <= u < order and 0 <= v < order
        assert u != v and v not in neighbors[u]
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def paths(g, start, limit):
    def walk(p):
        yield p
        if len(p) < limit:
            for y in g[p[-1]]:
                if y not in p:
                    yield from walk(p + (y,))

    yield from walk((start,))


def cycles(g, limit):
    for x in range(len(g)):
        for p in paths(g, x, limit):
            if len(p) >= 3 and x == min(p) and p[1] < p[-1] and x in g[p[-1]]:
                yield p


def connected_after(g, removed):
    remaining = set(range(len(g))).difference(removed)
    todo = [remaining.pop()]
    while todo:
        new = remaining & g[todo.pop()]
        remaining -= new
        todo.extend(new)
    return not remaining


def orbit(g, p):
    assert sorted(p) == list(range(len(g)))
    reached = {p}
    queue = [p]
    lengths = set()
    while queue:
        p = queue.pop()
        assert all(u in g[v] for u, v in zip(p, p[1:]))
        indices = sorted(p.index(x) for x in g[p[-1]])
        lengths.update(j - i + 2 for i, j in combinations(indices, 2))
        steps = [p[::-1]]
        for i in indices:
            if i < len(p) - 2:
                steps.append(p[:i+1] + p[:i:-1])
        for q in steps:
            if q not in reached:
                reached.add(q)
                queue.append(q)
    return len(reached), sorted(lengths)


def check_cubic():
    side = list(zip(range(22), range(1, 23))) + [
        (0, 10), (0, 19), (9, 21), (20, 22), (8, 18), (2, 4),
        (3, 11), (5, 13), (6, 17), (7, 15), (14, 16),
    ]
    edges = side + [(23 + a, 23 + b) for a, b in side]
    edges.extend((a, a + 23) for a in (1, 12, 22))
    g = graph(46, edges)
    assert all(len(ns) == 3 for ns in g)
    assert all(connected_after(g, pair) for pair in combinations(range(46), 2))
    p = tuple(range(23)) + tuple(range(45, 22, -1))
    result = orbit(g, p)
    assert result == (288, [3, 11, 13, 20, 22, 23])
    uncovered = {frozenset(e) for e in edges}
    found_16 = False
    for c in cycles(g, 17):
        assert len(c) not in (4, 8)
        found_16 |= len(c) == 16
        if len(c) in (5, 9, 17):
            uncovered.difference_update(
                frozenset(e) for e in zip(c, c[1:] + c[:1])
            )
    assert found_16 and not uncovered
    print("46 vertices, 3-connected cubic, orbit and fan lengths", result)


def check_three_arms():
    # Each arm has original vertices 0..5. Internal vertices of the
    # two length-eight paths have local labels 6..12 and 13..19.
    edges = []
    for base in (2, 22, 42):
        edges.extend([(0, base), (1, base + 5)])
        for p in [(0, 1, 4, 5, 2, 3, 0), (1, *range(6, 13), 2),
                  (3, *range(13, 20), 4)]:
            edges.extend((base + a, base + b) for a, b in zip(p, p[1:]))
    g = graph(62, edges)
    assert all(connected_after(g, [v]) for v in range(62))
    spectrum = sorted({len(c) for c in cycles(g, len(g))})
    assert spectrum == [6, 10, 11, 17, 18, 19, 20, 24, 26, 28, 33, 35, 42]
    ends = Counter()
    for x in range(62):
        for p in paths(g, x, len(g)):
            if len(p) == len(g):
                ends[x] += 1
    assert set(ends) == {base + i for base in (2, 22, 42) for i in range(6)}
    assert all(len(g[x]) == 3 for x in ends)
    assert sum(ends.values()) == 384
    print("62 vertices, oriented Hamilton paths", sum(ends.values()),
          "cycle lengths", spectrum)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_cubic()
    check_three_arms()
