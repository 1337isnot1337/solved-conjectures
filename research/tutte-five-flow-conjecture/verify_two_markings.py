"""Verify the two markings and cyclic connectivity of the four seven-cycles."""

from itertools import combinations


MATCHING = [
    (0, 17), (1, 11), (2, 23), (3, 20), (4, 8), (5, 24), (6, 14),
    (7, 26), (9, 21), (10, 19), (12, 22), (13, 16), (15, 25), (18, 27),
]
ORDER = 28
FACTOR = [(v, v - v % 7 + (v + 1) % 7) for v in range(ORDER)]
EDGES = FACTOR + MATCHING


def components(edges):
    neighbors = [set() for _ in range(ORDER)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    remaining = set(range(ORDER))
    groups = []
    while remaining:
        group = {remaining.pop()}
        stack = list(group)
        while stack:
            unseen = neighbors[stack.pop()] & remaining
            stack.extend(unseen)
            group.update(unseen)
            remaining.difference_update(unseen)
        groups.append(group)
    return groups


def marking(offsets):
    marks = [7 * i + offset for i, offset in enumerate(offsets)]
    paired_edges = []
    contracted = []
    for vertex, neighbor in FACTOR:
        offset = (vertex - marks[vertex // 7]) % 7
        target = paired_edges if offset % 2 else contracted
        target.append((vertex, neighbor))

    surviving = MATCHING + paired_edges
    pairs = {tuple(i for i, v in enumerate(marks) if v in group)
             for group in components(surviving)}
    pairs.discard(())
    groups = components(contracted)
    ordered = [next(group for group in groups if mark in group) for mark in marks]
    ordered.extend(group for group in groups if not set(marks) & group)
    owner = {v: i for i, group in enumerate(ordered) for v in group}
    cuts = [len(surviving) + 1] * 16
    for shore in range(1 << len(ordered)):
        width = sum(((shore >> owner[u]) ^ (shore >> owner[v])) & 1
                    for u, v in surviving)
        mask = shore & 15
        cuts[mask] = min(cuts[mask], width)
    assert all(cuts[1 << i] == 5 for i in range(4))
    values = tuple(cuts[mask] for mask in (3, 5, 9))
    positive = [mask for mask in (3, 5, 9) if cuts[mask] == 10
                and all(sum((mask >> i) & 1 for i in pair) == 1 for pair in pairs)]
    return pairs, values, positive


def cyclic_connectivity():
    neighbors = [set() for _ in range(ORDER)]
    for u, v in EDGES:
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert all(len(group) == 3 for group in neighbors)
    parent = {0: None}
    order = [0]
    for u in order:
        for v in sorted(neighbors[u] - parent.keys()):
            parent[v] = u
            order.append(v)
    assert len(order) == ORDER

    # A cut crossing at most six tree edges is an xor of their fundamental cuts.
    # Track each shore and its full physical set of crossing edges as bit masks.
    shore = [1 << v for v in range(ORDER)]
    for v in reversed(order[1:]):
        shore[parent[v]] |= shore[v]
    cuts = [sum(1 << j for j, (u, v) in enumerate(EDGES)
                if ((part >> u) ^ (part >> v)) & 1) for part in shore]

    def has_cycle(mask):
        vertices = {v for v in range(ORDER) if (mask >> v) & 1}
        while vertices:
            v = vertices.pop()
            stack = [(v, None)]
            while stack:
                u, previous = stack.pop()
                for w in neighbors[u]:
                    if w == previous or not (mask >> w) & 1:
                        continue
                    if w not in vertices:
                        return True
                    vertices.remove(w)
                    stack.append((w, u))
        return False

    full = (1 << ORDER) - 1
    best = len(EDGES)
    for width in range(1, 7):
        for chosen in combinations(order[1:], width):
            crossing = 0
            for v in chosen:
                crossing ^= cuts[v]
            actual = crossing.bit_count()
            if actual >= best or actual > 6:
                continue
            part = 0
            for v in chosen:
                part ^= shore[v]
            if has_cycle(part) and has_cycle(full ^ part):
                best = actual
    return best


if __name__ == "__main__":
    assert cyclic_connectivity() == 6
    assert marking((1, 4, 0, 0)) == ({(0, 1), (2, 3)}, (8, 8, 10), [9])
    assert marking((1, 2, 5, 5)) == ({(0, 2), (1, 3)}, (8, 8, 8), [])
    print("Cyclic edge connectivity 6. The first marking routes and the second fails.")
