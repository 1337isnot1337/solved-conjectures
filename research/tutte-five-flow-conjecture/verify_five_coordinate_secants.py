"""Exclude covers by eight full-support normals with all five coordinate secants.

Run with Python 3.10 or later. Each normal and each test point is represented
by a projective F5 tuple with first coordinate one. Choose one witnessing pair
of normals for each coordinate axis. On traversing its edge in the secant
graph, that coordinate alone changes by a factor in {2, 3, 4} up to scaling.

A cycle using distinct axes must use all five: returning projectively requires
all five accumulated factors to agree, and an unused axis has factor one.
Thus the selected five edges form either a five-cycle or a forest. A forest
with at most eight vertices has at most three components. The five partitions
in PARTITIONS list all possibilities for their numbers of edges. Every cycle
occurs among the five-edge paths, with the last vertex equal to the first.

For each forest shape, coordinate permutations let us number its edges in
the given traversal order. Independent coordinate scaling fixes its first
root at (1,1,1,1,1); each later root ranges over the full torus. Additional
normals anywhere in the torus may fill the remaining slots. Different forest
components in a true witness have disjoint vertices. The enumeration also
tests placements that overlap across components, using the nominal forest
size there. All disjoint placements receive their full allowance; for a
single component we explicitly count distinct vertices to include five-cycles.
"""

from functools import lru_cache
from itertools import product
from math import prod


POINTS = [(1,) + point for point in product(range(1, 5), repeat=4)]
INDEX = {point: index for index, point in enumerate(POINTS)}
ALL = (1 << len(POINTS)) - 1
SECTIONS = [
    sum(1 << j for j, point in enumerate(POINTS)
        if sum(x * y for x, y in zip(normal, point)) % 5 == 0)
    for normal in POINTS
]

# A tuple gives the parent of each nonroot vertex, in increasing order.
# For five edges the shapes are the path, star, subdivided four-star,
# double star, and the two three-armed trees with lengths 3+1+1 or 2+2+1.
TREES = {
    1: [(0,)],
    2: [(0, 1)],
    3: [(0, 1, 2), (0, 0, 0)],
    4: [(0, 1, 2, 3), (0, 0, 0, 0), (0, 0, 0, 1)],
    5: [(0, 1, 2, 3, 4), (0, 0, 0, 0, 0), (0, 0, 0, 0, 1),
        (0, 0, 0, 1, 1), (0, 0, 0, 1, 4), (0, 0, 0, 1, 2)],
}
PARTITIONS = [(5,), (4, 1), (3, 2), (3, 1, 1), (2, 2, 1)]


def bit_indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


@lru_cache(None)
def neighbor(row, axis, factor):
    point = list(POINTS[row])
    point[axis] = point[axis] * factor % 5
    scale = pow(point[0], -1, 5)
    return INDEX[tuple(x * scale % 5 for x in point)]


@lru_cache(None)
def component_placements(tree, first_axis, fix_root):
    """List (distinct vertex count, covered parameter points) for a tree."""
    placements = []
    for anchor in range(1 if fix_root else len(POINTS)):
        for factors in product((2, 3, 4), repeat=len(tree)):
            vertices = [anchor]
            covered = SECTIONS[anchor]
            for offset, (parent, factor) in enumerate(zip(tree, factors)):
                child = neighbor(vertices[parent], first_axis + offset, factor)
                vertices.append(child)
                covered |= SECTIONS[child]
            placements.append((len(set(vertices)), covered))
    return placements


def arbitrary_completion(uncovered, slots):
    if not uncovered:
        return True
    if slots == 0 or uncovered.bit_count() > slots * 51:
        return False
    if slots == 1:
        candidates = ALL
        for point in bit_indices(uncovered):
            # Incidence is symmetric: this also lists the normals at point.
            candidates &= SECTIONS[point]
            if not candidates:
                return False
        return True
    first = (uncovered & -uncovered).bit_length() - 1
    return any(
        arbitrary_completion(uncovered & ~SECTIONS[normal], slots - 1)
        for normal in bit_indices(SECTIONS[first])
    )


@lru_cache(None)
def last_component_incidence(tree, first_axis):
    """For each point, record all last-component placements that cover it."""
    placements = component_placements(tree, first_axis, False)
    width = (len(placements) + 7) // 8
    columns = [bytearray(width) for _ in POINTS]
    for placement, (_, covered) in enumerate(placements):
        for point in bit_indices(covered):
            columns[point][placement // 8] |= 1 << (placement % 8)
    return (1 << len(placements)) - 1, [
        int.from_bytes(column, "little") for column in columns
    ]


def last_component_covers(uncovered, tree, first_axis):
    candidates, incidence = last_component_incidence(tree, first_axis)
    for point in bit_indices(uncovered):
        candidates &= incidence[point]
        if not candidates:
            return False
    return True


def forest_has_cover(forest):
    def extend(component, first_axis, covered, order):
        if component == len(forest):
            return arbitrary_completion(ALL ^ covered, 8 - order)
        tree = forest[component]
        if len(forest) == 3 and component == 2:
            # All eight slots belong to the chosen forest. Intersecting the
            # last component's incidence columns checks every placement at once.
            return last_component_covers(ALL ^ covered, tree, first_axis)
        placements = component_placements(tree, first_axis, component == 0)
        return any(
            extend(component + 1, first_axis + len(tree),
                   covered | local_cover, order + local_order)
            for local_order, local_cover in placements
        )

    return extend(0, 0, 0, 0)


def main():
    if len(POINTS) != 256 or any(section.bit_count() != 51 for section in SECTIONS):
        raise AssertionError("incorrect projective sections")
    # The path catalogue includes exactly three normalized five-cycle closings.
    path = component_placements((0, 1, 2, 3, 4), 0, True)
    if sum(order == 5 for order, _ in path) != 3:
        raise AssertionError("five-cycle enumeration missing")
    total = 0
    for part in PARTITIONS:
        for forest in product(*(TREES[edges] for edges in part)):
            if forest_has_cover(forest):
                raise AssertionError(f"unexpected eight-normal cover at {forest}")
        cases = 3**5 * 256**(len(part) - 1) * prod(len(TREES[e]) for e in part)
        total += cases
        print(f"{part}: no cover among {cases:,} normalized placements")
    if total != 48_088_242:
        raise AssertionError("incorrect number of normalized placements")
    print(f"No eight-normal cover with all five coordinate secants ({total:,} placements).")


if __name__ == "__main__":
    main()
