"""Finite diagnostics for the comb and caterpillar proofs, Python 3.12."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def require(statement):
    if not statement:
        raise AssertionError("failed proof diagnostic")


def digraph(order, arcs):
    out = [set() for _ in range(order)]
    for x, y in arcs:
        out[x].add(y)
    return out


def closure(out):
    reach = [s.copy() for s in out]
    for i in range(len(out)):
        for row in reach:
            if i in row:
                row.update(reach[i])
    return reach


def induced(out, spine, leaves, candidates=()):
    vertices = set(spine) | set(leaves)
    require(len(vertices) == len(spine) + len(leaves))
    require(vertices.isdisjoint(candidates))
    expected = set(zip(spine, spine[1:])) | set(zip(spine, leaves))
    expected.update((spine[-1], z) for z in candidates)
    vertices.update(candidates)
    require({(x, y) for x in vertices for y in out[x] & vertices} == expected)


def check_hasse(out, stats):
    reach = closure(out)
    if any(out[x] & reach[y] for x, row in enumerate(out) for y in row):
        return
    stats["cover orientations"] += 1

    def step(path, leaves, marks, group):
        induced(out, path, leaves, group)
        for i, mark in enumerate(marks):
            if mark == 2:
                for z in group:
                    for u in {z} | reach[z]:
                        require(u not in out[leaves[i]] and leaves[i] not in out[u])
        for x, y in permutations(sorted(group), 2):
            parts = defaultdict(set)
            for z in out[x] - out[y]:
                contacts = [i for i, w in enumerate(leaves) if z in out[w]]
                parts[min(contacts, default=len(leaves))].add(z)
            require(set().union(*parts.values()) == out[x] - out[y])
            for i, block in parts.items():
                if i == len(leaves):
                    new = path + (x,), leaves + (y,), marks + (1,)
                    stats["extensions"] += 1
                else:
                    require(marks[i] == 1)
                    new = (path[:i+1] + (leaves[i],),
                           leaves[:i] + (path[i+1],), marks[:i] + (2,))
                    stats["switches"] += 1
                    if i + 1 < len(leaves):
                        stats["switches losing suffix"] += 1
                require(new[-1] > marks)
                step(*new, block)

    for v, group in enumerate(out):
        step((v,), (), (), group)


def check_shifts(labels, out, stats):
    for k in (1, 2):
        early = [set() for _ in labels]
        ordinary = [set() for _ in labels]
        for v, row in enumerate(out):
            for y in row:
                earlier = {z for z in row if labels[z][1] < labels[y][1]}
                (early if len(earlier) >= k else ordinary)[v].add(y)
            if ordinary[v]:
                greatest = max(labels[y][1] for y in ordinary[v])
                require(sum(labels[y][1] < greatest for y in ordinary[v]) < k)

        def paths(spine, leaves):
            tip = spine[-1]
            for y in early[tip]:
                smaller = {z for z in out[tip] if labels[z][1] < labels[y][1]}
                for picked in combinations(sorted(smaller), k):
                    next_spine, next_leaves = spine + (y,), leaves + picked
                    verts = set(next_spine + next_leaves)
                    require(len(verts) == len(next_spine) + len(next_leaves))
                    wanted = set(zip(next_spine, next_spine[1:]))
                    wanted.update((spine[i // k], z) for i, z in enumerate(next_leaves))
                    require({(x, z) for x in verts for z in out[x] & verts} == wanted)
                    stats[f"exceptional paths k={k}"] += 1
                    paths(next_spine, next_leaves)

        for v in range(len(out)):
            paths((v,), ())


def check_groups(stats):
    # Columns are single possible targets, encoded by the vertices reaching them.
    # Check the union inclusions used to charge costs in the coloring lemma.
    for k in (1, 2, 3):
        size = k + 1
        a, b = set(range(size)), set(range(size, 2 * size))
        j, h = set(range(k)), set(range(size, size + k))
        for pattern in product((False, True), repeat=2 * size):
            hit = {i for i, bit in enumerate(pattern) if bit}
            if hit & a and not hit & b:
                require((not hit & j and hit & (a - j)) or
                        (hit & j and not hit & h))
            exception = 0 < len(hit & a) < size - k + 1
            charged = any(not hit.intersection(skip) and hit & (a - set(skip))
                          for skip in combinations(a, k))
            require(exception == charged)
            stats["union tests"] += 1


def main():
    stats = Counter()
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for bits in product((False, True), repeat=len(pairs)):
            arcs = [e for e, bit in zip(pairs, bits) if bit]
            check_hasse(digraph(n, arcs), stats)
    # Earliest contact erases two forks. Both new candidates have a common
    # passive leaf. Subsequent extension must keep it harmless.
    edges = [(0, 1), (0, 2), (1, 3), (1, 4), (3, 5), (3, 6), (5, 7),
             (5, 8), (7, 9), (7, 10), (2, 9), (2, 10), (9, 11), (9, 12)]
    check_hasse(digraph(13, edges), stats)
    require(stats["switches losing suffix"] > 0)

    labels = [(0, 1), (1, 2), (1, 2), (1, 4), (4, 5), (4, 5), (4, 6), (6, 7)]
    possible = [(x, y) for x, row in enumerate(labels) for y, col in enumerate(labels)
                if row[1] == col[0]]
    for bits in product((False, True), repeat=len(possible)):
        arcs = [e for e, bit in zip(possible, bits) if bit]
        check_shifts(labels, digraph(len(labels), arcs), stats)
        stats["shift subgraphs"] += 1
    check_groups(stats)
    for key, count in sorted(stats.items()):
        print(key, count)


if __name__ == "__main__":
    main()
