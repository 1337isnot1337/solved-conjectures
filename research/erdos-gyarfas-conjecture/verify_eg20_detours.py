"""Finite checks for DETOUR-MATRIX-EG20.md. Standard library, Python 3.12+."""

from itertools import combinations, product


def connected(pairs):
    """Glue the second tip of one list to the first of the next."""
    graph = {x: [] for pair in pairs for x in pair}
    for i, (x, _) in enumerate(pairs):
        y = pairs[i - 1][1]
        graph[x].append(y)
        graph[y].append(x)
    seen = set()
    stack = [pairs[0][0]]
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack.extend(graph[x])
    return len(seen) == len(graph)


def rectangle(signs, offset=0):
    x, y, z = signs
    pairs = [(0, 1), (2, 3), (0, 2), (1, 3)]
    return [tuple(v + offset for v in pair[::s]) for pair, s in zip(pairs, (x, y, z, z))]


def check_switches():
    table = {
        (1, 1, 1): [4, 2, 1, 1, 0, 1],
        (-1, -1, -1): [1, 0, 3, 2, 5, 4],
        (1, -1, -1): [0, 1, 3, 0, 4, 3],
        (-1, 1, -1): [0, 1, 0, 2, 4, 2],
    }
    orders = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 2, 3, 1),
              (2, 0, 1, 3), (2, 0, 3, 1), (2, 3, 0, 1)]
    for signs in product((1, -1), repeat=3):
        assert connected(rectangle(signs)) == (signs not in table)
    for signs, columns in table.items():
        a, b = rectangle(signs), rectangle(signs, 4)
        row_pairs, column_pairs = a[:2] + b[:2], a[2:] + b[2:]
        for rows, column_index in zip(orders, columns, strict=True):
            word = [row_pairs[j] for j in rows]
            word.extend(column_pairs[j] for j in orders[column_index])
            assert connected(word)
    print("8 four-edge types and 24 eight-edge choices passed")


def partitions(tips):
    if not tips:
        yield ()
        return
    for u, v in combinations(tips[1:], 2):
        triple = (tips[0], u, v)
        for rest in partitions(tuple(x for x in tips if x not in triple)):
            yield (triple,) + rest


def alternative_masks(n, triples):
    """Independent simple-cycle DFS. Record cycle edges used with a spoke."""
    adjacency = [[] for _ in range(n + len(triples))]

    def edge(u, v, bit):
        adjacency[u].append((v, bit))
        adjacency[v].append((u, bit))

    for i in range(n):
        edge(i, (i + 1) % n, 1 << i)
    for j, triple in enumerate(triples):
        for x in triple:
            edge(x, n + j, 0)
    masks = set()
    for start in range(n):
        stack = [(start, 1 << start, 0)]
        while stack:
            v, visited, mask = stack.pop()
            for u, bit in adjacency[v]:
                if u == start and visited.bit_count() >= 3 and visited >> n:
                    masks.add(mask | bit)
                elif u > start and not (visited >> u) & 1:
                    stack.append((u, visited | (1 << u), mask | bit))
    return masks


def exposed(n, triples, forced):
    black = {v for i in range(n) if forced >> i & 1 for v in (i, (i + 1) % n)}
    while True:
        old = len(black)
        for triple in triples:
            if black.issuperset(triple):
                for i in triple:
                    left, right = (i - 1) % n, (i + 1) % n
                    if left in black or right in black:
                        black.update((left, right))
        if len(black) == old:
            return old == n


def check_exposure():
    cases = unique = stalled = 0
    for t in (1, 2, 3):
        n = 3 * t
        for triples in partitions(tuple(range(n))):
            masks = alternative_masks(n, triples)
            for forced in range(1, 1 << n):
                cases += 1
                complete = exposed(n, triples, forced)
                stalled += not complete
                if not any(m & forced == forced for m in masks):
                    unique += 1
                    assert complete, (triples, forced)
                    s = forced.bit_count()
                    assert t <= s * (s - 1)
    print(f"{cases} cases, {unique} unique, {stalled} stalled, no failure")


if __name__ == "__main__":
    check_switches()
    check_exposure()
