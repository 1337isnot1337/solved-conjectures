"""Verify both order-33 transposition examples using only the standard library."""

from collections import Counter
from itertools import combinations
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def starter():
    """Translate one matching of Z/11 x Z/3, keeping point 33 fixed."""
    blocks = [0, 1, 4, 7, 2, 9, 8, 6, 10, 5, 3]
    offsets = [0, 0, 2, 1, 0, 0, 0, 2, 2, 1, 0]

    def point(i, shift=0):
        return 3 * blocks[i] + (offsets[i] + shift) % 3

    edges = [(33, point(0)), (point(10, 1), point(10, 2))]
    for i in range(0, 10, 2):
        edges.append((point(i + 1), point(i + 2)))
        for s in [1, 2]:
            edges.append((point(i, s), point(i + 1, -s)))

    def translate(x, a, b):
        if x == 33:
            return 33
        return 3 * ((x // 3 + a) % 11) + (x + b) % 3

    palette = []
    for a in range(11):
        for b in range(3):
            row = [-1] * 34
            for x, y in edges:
                u, v = translate(x, a, b), translate(y, a, b)
                row[u], row[v] = v, u
            palette.append(row)
    return palette


def check_palette(palette):
    require(len(palette) == 33, "wrong palette size")
    for row in palette:
        require(sorted(row) == list(range(34)), "not a permutation")
        require(all(row[row[x]] == x != row[x] for x in range(34)), "not a matching")
    for x in range(34):
        require({row[x] for row in palette} == set(range(34)) - {x}, "reused edge")


def components(labels, partner):
    """Contract the eleven triples and keep the root as vertex 11."""
    graph = [set() for _ in range(12)]
    for i, j in enumerate(partner):
        graph[labels[i]].add(labels[j])
    parts = []
    todo = set(range(12))
    while todo:
        group = [todo.pop()]
        for i in group:
            for j in graph[i] & todo:
                group.append(j)
                todo.remove(j)
        parts.append(tuple(sorted(group)))
    return sorted(parts)


def exchange(labels, x, y):
    result = labels[:]
    result[x], result[y] = result[y], result[x]
    return result


def failed(labels, palette):
    return [c for c, row in enumerate(palette) if len(components(labels, row)) > 1]


def main():
    cyclic = starter()
    path = Path(__file__).with_name("switch33.txt")
    single = [list(map(int, row.split())) for row in path.read_text().splitlines()]
    check_palette(cyclic)
    check_palette(single)
    start = [i // 3 for i in range(34)]
    require(not failed(start, cyclic), "starter fails")
    require(failed(start, single) == [12], "wrong initial failure")
    require(components(start, single[12]) == [(0, 1), tuple(range(2, 12))],
            "wrong initial cut")
    total, crossing, within = Counter(), Counter(), Counter()
    for x, y in combinations(range(33), 2):
        if start[x] == start[y]:
            continue
        labels = exchange(start, x, y)
        total[len(failed(labels, cyclic))] += 1
        bad = failed(labels, single)
        if x < 6 <= y:
            require(12 not in bad, "crossing did not repair")
            crossing[len(bad)] += 1
        else:
            require(12 in bad, "within-side move repaired cut")
            within[len(bad)] += 1
    require(total == {2: 330, 3: 165}, "wrong starter counts")
    require(crossing == {2: 103, 3: 46, 4: 13}, "wrong crossing counts")
    require(sum(within.values()) == 333, "wrong count of within-side moves")
    end = exchange(exchange(start, 0, 6), 1, 22)
    require(not failed(end, single), "double exchange fails")
    print("Starter failures", sorted(total.items()))
    print("One-cut crossing failures", sorted(crossing.items()))
    print("One-cut within-side failures", sorted(within.items()))
    print("Two-exchange repair verified")


if __name__ == "__main__":
    main()
