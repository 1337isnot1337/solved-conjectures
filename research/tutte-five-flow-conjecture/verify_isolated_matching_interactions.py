"""Verify the exact-zero-set construction on the incidence graph of PG(2,16).

Run this file with Python 3. No third-party libraries are needed.
"""

from collections import Counter
from random import Random


FIELD_ORDER = 16
POLYGON_SIZE = FIELD_ORDER + 1


def multiply(a, b):
    """Multiply polynomials modulo x^4 + x + 1 in characteristic two."""
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        if a & FIELD_ORDER:
            a ^= 0b10011
        b >>= 1
    return product


def projective_incidence():
    # Normalize the first nonzero coordinate to 1 for points and dual lines.
    field = range(FIELD_ORDER)
    triples = [(1, a, b) for a in field for b in field]
    triples += [(0, 1, b) for b in field] + [(0, 0, 1)]
    adjacency = []
    for x, y, z in triples:
        incident = {
            line for line, (a, b, c) in enumerate(triples)
            if multiply(a, x) ^ multiply(b, y) ^ multiply(c, z) == 0
        }
        adjacency.append(incident)
    assert len(triples) == 273
    assert all(len(neighbors) == POLYGON_SIZE for neighbors in adjacency)
    assert all(len(left & right) == 1 for i, left in enumerate(adjacency)
               for right in adjacency[i + 1:])
    return adjacency


def perfect_matchings(adjacency):
    remaining = [neighbors.copy() for neighbors in adjacency]
    for _ in range(POLYGON_SIZE):
        owner = {}

        def augment(point, visited_lines):
            for line in sorted(remaining[point]):
                if line in visited_lines:
                    continue
                visited_lines.add(line)
                if line not in owner or augment(owner[line], visited_lines):
                    owner[line] = point
                    return True
            return False

        for point in range(len(remaining)):
            if not augment(point, set()):
                raise ValueError("No augmenting path for the next perfect matching")
        assert len(owner) == len(remaining)
        for line, point in owner.items():
            remaining[point].remove(line)
        yield owner
    assert all(not neighbors for neighbors in remaining)


def make_edges():
    adjacency = projective_incidence()
    side_size = len(adjacency)
    polygon_count = 2 * side_size
    # Values on the forward polygon edges; the final edge is marked.
    values = (1, 2, 4, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 4, 0)
    assert len(values) == POLYGON_SIZE
    increments = [(value - values[i - 1]) % 5 for i, value in enumerate(values)]
    assert all(increments)
    marked_positions = {0, POLYGON_SIZE - 1}
    permutation = list(range(POLYGON_SIZE))
    for left, right in [(0, 4), (POLYGON_SIZE - 1, 8)]:
        permutation[left], permutation[right] = right, left

    def vertex(polygon, position):
        return POLYGON_SIZE * polygon + position

    # (tail, head, base value, polygon index); an external edge has no index.
    edges = []
    marked = {}
    for polygon in range(polygon_count):
        sign = 1 if polygon < side_size else -1
        for i, value in enumerate(values):
            if i == POLYGON_SIZE - 1:
                marked[polygon] = len(edges)
            edges.append((vertex(polygon, i), vertex(polygon, (i + 1) % POLYGON_SIZE),
                          sign * value, polygon))

    for label, matching in enumerate(perfect_matchings(adjacency)):
        line_position = permutation[label]  # The permutation is an involution.
        assert increments[line_position] == increments[label]
        assert label % 2 == line_position % 2
        assert label not in marked_positions or line_position not in marked_positions
        for line, point in matching.items():
            edges.append((vertex(side_size + line, line_position), vertex(point, label),
                          increments[label], None))
    return polygon_count, edges, marked


def main():
    polygon_count, edges, marked = make_edges()
    side_size = polygon_count // 2
    vertex_count = POLYGON_SIZE * polygon_count
    degrees = Counter(v for tail, head, _, _ in edges for v in (tail, head))
    assert len(degrees) == vertex_count and set(degrees.values()) == {3}
    assert len({tuple(sorted((a, b))) for a, b, _, _ in edges}) == len(edges)

    rng = Random(362)
    selections = [
        set(), set(range(polygon_count)), {3}, {side_size + 7},
        set(range(1, polygon_count, 2)),
        {p for p in range(polygon_count) if rng.getrandbits(1)},
    ]
    for selection in selections:
        expected = {marked[polygon] for polygon in selection}
        actual = set()
        divergence = [0] * vertex_count
        for index, (tail, head, base, polygon) in enumerate(edges):
            value = base
            if polygon is not None and polygon not in selection:
                value += 2 if polygon < side_size else -2
            divergence[tail] += value
            divergence[head] -= value
            if value % 5 == 0:
                actual.add(index)
        assert actual == expected and all(d % 5 == 0 for d in divergence)

    print(f"PG(2,16): {polygon_count} marked edges, {vertex_count} vertices, "
          f"{len(edges)} edges")
    print("Verified exact zero-set sizes:", [len(selection) for selection in selections])


if __name__ == "__main__":
    main()
