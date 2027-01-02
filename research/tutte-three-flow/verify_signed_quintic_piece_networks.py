"""Check cuts, convex boundary prescriptions, and physical orientations in signed pieces."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def chamber(monochromatic):
    edges = {(i, j) for i in range(5) for j in range(5, 10)}
    edges.difference_update({(2, 7), (3, 8)})
    if monochromatic:
        edges.difference_update({(0, 5), (1, 6)})
        edges.update({(0, 1), (5, 6)})
    return sorted(edges), (2, 7, 3, 8)


def contains_cycle(vertices, edges):
    parent = {v: v for v in vertices}

    def root(v):
        while v != parent[v]:
            v = parent[v]
        return v

    for u, v in edges:
        if u in vertices and v in vertices:
            a, b = root(u), root(v)
            if a == b:
                return True
            parent[a] = b
    return False


def check_shores(monochromatic):
    edges, ports = chamber(monochromatic)
    vertices = set(range(10))
    cyclic_width = len(edges) + 1
    directions = [word for word in product((-1, 1), repeat=4) if sum(word) == 0]
    shore_count = 0
    worst = Fraction(0)
    for mask in range(1, (1 << 10) - 1):
        shore = {v for v in vertices if mask & (1 << v)}
        width = sum((u in shore) != (v in shore) for u, v in edges)
        cyclic = contains_cycle(shore, edges) and contains_cycle(vertices - shore, edges)
        if cyclic:
            cyclic_width = min(cyclic_width, width)
        imbalance = sum(1 if v < 5 else -1 for v in shore)
        ratio = Fraction(abs(imbalance), width)
        worst = max(worst, ratio)
        if not cyclic:
            assert ratio <= Fraction(3, 11)
        for word in directions:
            # The balanced cube slice has these six vertices. Scale all currents by five.
            boundary = sum(sign for v, sign in zip(ports, word) if v in shore)
            assert abs(15 * imbalance - boundary) <= 5 * width
            if not cyclic:
                assert abs(6 * imbalance - boundary) <= 2 * width
        shore_count += 1
    assert cyclic_width >= (8 if monochromatic else 4)
    assert worst <= Fraction(3, 10)
    return shore_count, cyclic_width, worst


def realize_orientations():
    edges, ports = chamber(True)
    physical = [((i, u), (i, v)) for i in range(5) for u, v in edges]
    neighbors = {i: [j for j in range(5) if j != i] for i in range(5)}
    socket = {(i, j): (i, ports[k]) for i in range(5) for k, j in enumerate(neighbors[i])}
    physical.extend((socket[i, j], socket[j, i]) for i, j in combinations(range(5), 2))
    degrees = Counter(v for edge in physical for v in edge)
    assert set(degrees.values()) == {5}
    for phases in product((-1, 1), repeat=5):
        quota = {v: (5 + 3 * phases[v[0]] * (1 if v[1] < 5 else -1)) // 2 for v in degrees}
        slots = {v: [(v, k) for k in range(size)] for v, size in quota.items()}
        owner = {}

        def insert(edge, seen):
            for endpoint in physical[edge]:
                for slot in slots[endpoint]:
                    if slot in seen:
                        continue
                    seen.add(slot)
                    if slot not in owner or insert(owner[slot], seen):
                        owner[slot] = edge
                        return True
            return False

        for edge in range(len(physical)):
            assert insert(edge, set())
        tails = {edge: v for (v, k), edge in owner.items()}
        assert len(tails) == len(physical)
        assert all(tails[i] in edge for i, edge in enumerate(physical))
        outdegree = Counter(tails.values())
        assert all(outdegree[v] == quota[v] and (2 * outdegree[v] - 5) % 3 == 0 for v in degrees)
    return 2 ** 5


if __name__ == "__main__":
    for matched in (False, True):
        count, width, ratio = check_shores(matched)
        print(f"Matched defects {matched}: {count} shores, cyclic width {width}, largest ratio {ratio}")
    print(f"All {realize_orientations()} phase choices realized on the fifty-site quintic network")
