"""Replay the small local counts and the Markström routing in INTERVAL-PROJECTIONS.md."""

from collections import Counter
from itertools import combinations, permutations


def forbidden(adj):
    def extend(path):
        if len(path) in (4, 8) and path[0] in adj[path[-1]]:
            return True
        return len(path) < 8 and any(
            extend(path + (x,)) for x in adj[path[-1]] if x > path[0] and x not in path
        )

    return any(extend((v,)) for v in range(len(adj)))


def canonical(adj, ports):
    # Put the three ports first in any order. Number the remaining vertices
    # when first visited, trying all orders of the new neighbors.
    def code(order, left):
        if not left:
            rank = {x: i for i, x in enumerate(order)}
            return tuple(sum(1 << rank[y] for y in adj[x]) for x in order)
        x = next(x for x in order if adj[x] & left)
        new = adj[x] & left
        return min(code(order + p, left - new) for p in permutations(new))

    return min(code(p, set(range(len(adj))) - ports) for p in permutations(ports))


def local_counts(d):
    # The concatenated turns are one cyclic word of length 3d.
    types = {}

    def append(word, adj):
        i = len(word)
        if i == 3 * d + 1:
            ports = set(word[::d])
            if any(len(adj[x]) > 2 for x in ports) or forbidden(adj):
                return
            types[canonical(adj, ports)] = sum(len(adj[x]) == 2 for x in ports)
            return
        # Each turn is simple. Reuse between turns is permitted.
        current = word[d * ((i - 1) // d):]
        for y in ([0] if i == 3 * d else range(len(adj) + 1)):
            if y in current:
                continue
            x = word[-1]
            new = adj + [set()] if y == len(adj) else adj.copy()
            new[x] = new[x] | {y}
            new[y] = new[y] | {x}
            if max(len(new[x]), len(new[y])) <= 3:
                append(word + (y,), new)

    append((0,), [set()])
    counts = Counter(types.values())
    return [counts[i] for i in range(4)]


def check_example():
    # Second graph in MARKSTROM_EXAMPLES in Fang's check_binary_examples.py.
    graph6 = "WK?Y?CAGK?G`?G??_?O_@????@WOO@O?C@O??OOK??O??D@"
    n = ord(graph6[0]) - 63
    bits = iter("".join(f"{ord(c) - 63:06b}" for c in graph6[1:]))
    adj = [set() for _ in range(n)]
    for v in range(n):
        for u in range(v):
            if next(bits) == "1":
                adj[u].add(v)
                adj[v].add(u)
    assert n == 24 and all(len(row) == 3 for row in adj) and not forbidden(adj)
    cells = [
        [(6, 1, 11, 5), (6, 8, 12, 14), (5, 3, 15, 14)],
        [(9, 20, 21, 13), (9, 20, 21, 7), (13, 21, 20, 7)],
        [(10, 18, 19, 4), (10, 18, 19, 2), (4, 18, 19, 2)],
        [(23, 16, 22, 0), (23, 22, 16, 17), (0, 22, 16, 17)],
    ]
    links = [(6, 7), (9, 2), (5, 4), (10, 0), (23, 14), (13, 17)]
    owner, turns, ports = {}, {}, {}
    for i, paths in enumerate(cells):
        for path in paths:
            assert len(set(path)) == len(path) == 4
            assert all(y in adj[x] for x, y in zip(path, path[1:]))
            for x in path:
                assert owner.setdefault(x, i) == i
            turns[path[0], path[-1]] = path
            turns[path[-1], path[0]] = path[::-1]
    assert len(owner) == n
    for a, b in links:
        assert b in adj[a]
        ports[owner[a], owner[b]] = a
        ports[owner[b], owner[a]] = b
    assert set(ports) == set(permutations(range(4), 2))
    for middle in permutations((1, 2, 3)):
        cycle = (0,) + middle
        walk = ()
        for i, v in enumerate(cycle):
            a, b = ports[v, cycle[i - 1]], ports[v, cycle[(i + 1) % 4]]
            walk += turns[a, b]
        assert len(set(walk)) == len(walk) == 16
        assert all(y in adj[x] for x, y in zip(walk, walk[1:] + walk[:1]))
    print("All three K4 quadrilaterals lift in both orientations.")


def check_replacements():
    # Garcia, section 3. H15 uses two copies of H7 and one new vertex z.
    small = "va ab bw cv wd ac cu ud db".split()
    large = [(x + side, y + side) for x, y in small for side in "AB"]
    large += [("vA", "vB"), ("wA", "z"), ("z", "wB")]
    for edges, ports, minima in [
        (small, "uvw", [2, 2, 3]),
        (large, ("z", "uB", "uA"), [3, 3, 5]),
    ]:
        adj = {}
        for x, y in edges:
            adj.setdefault(x, set()).add(y)
            adj.setdefault(y, set()).add(x)

        def lengths(path, end):
            if path[-1] == end:
                yield len(path) - 1
            else:
                for nxt in adj[path[-1]] - set(path):
                    yield from lengths(path + (nxt,), end)

        for (x, y), first in zip(combinations(ports, 2), minima):
            assert set(lengths((x,), y)) == set(range(first, len(adj)))
        print(f"H{len(adj)} lower endpoints {minima}, upper endpoint {len(adj) - 1}")


if __name__ == "__main__":
    for length, expected in [(3, [1, 2, 2, 2]), (4, [3, 2, 8, 11])]:
        actual = local_counts(length)
        assert actual == expected
        print(length, actual, sum(actual))
    check_example()
    check_replacements()
