#!/usr/bin/env python3
"""Replay the exact bounded-width proof for clean opposite-color thin runs."""
from itertools import combinations

EXPECTED = {
    3: (1, 3, 3, 0),
    4: (1, 6, 18, 30, 24, 12, 0),
    5: (1, 10, 60, 240, 690, 1440, 1680, 360, 60, 0),
}


def replay(width, levels):
    graph = [set() for _ in range(2 * levels)]
    counts = [0] * (levels + 1)

    def exact_path(start, end, length):
        def dfs(u, left, seen):
            if u == end:
                return left == 0
            if left == 0:
                return False
            return any(dfs(v, left - 1, seen | (1 << v))
                       for v in graph[u] if not seen & (1 << v))
        return dfs(start, length, 1 << start)

    def extend(active, layer):
        assert len(active) == width
        counts[layer] += 1
        if layer == levels:
            return
        output, entry = 2 * layer, 2 * layer + 1
        tried = set()
        assert not graph[output] and not graph[entry]
        for i, j in combinations(range(width), 2):
            u, v = active[i], active[j]
            pair = tuple(sorted((u, v)))
            if u == v or pair in tried:
                continue
            tried.add(pair)
            if u >= 0 and v >= 0 and any(exact_path(u, v, l) for l in (2, 6)):
                continue
            graph[output].add(entry)
            graph[entry].add(output)
            for z in (u, v):
                if z >= 0:
                    graph[z].add(entry)
                    graph[entry].add(z)
            following = tuple(x for pos, x in enumerate(active) if pos not in (i, j))
            extend(following + (output, output), layer + 1)
            for z in (u, v):
                if z >= 0:
                    graph[z].remove(entry)
            graph[output].clear()
            graph[entry].clear()

    extend(tuple(-i - 1 for i in range(width)), 0)
    return tuple(counts)


if __name__ == "__main__":
    for width, expected in EXPECTED.items():
        result = replay(width, len(expected) - 1)
        assert result == expected and result[-1] == 0, (width, result)
        print(width, result)

