"""Check the two-anchor criterion by independent tests for a saturated cycle."""

from itertools import combinations, permutations, product
from random import Random


def component_excess(edges):
    vertices = {v for edge in edges for v in edge}
    total = 0
    while vertices:
        component = {vertices.pop()}
        while True:
            expanded = component.union(*(e for e in edges if component.intersection(e)))
            if expanded == component:
                break
            component = expanded
        vertices.difference_update(component)
        edge_count = sum(u in component for u, _ in edges)
        total += max(0, edge_count - len(component))
    return total


def has_saturated_cycle(edges):
    # Every label must see its two anchors and both ordinary endpoints.
    x, y = -2, -1
    ordinary = sorted({v for edge in edges for v in edge})
    for size in range(2, len(ordinary) + 1):
        for chosen in combinations(ordinary, size):
            supports = [
                {x, y, u, v} for u, v in edges if u in chosen and v in chosen
            ]
            if len(supports) < size + 2:
                continue
            for order in permutations((y,) + chosen):
                if order[0] > order[-1]:
                    continue
                cycle = (x,) + order
                gaps = list(zip(cycle, cycle[1:] + cycle[:1]))
                options = [
                    [i for i, support in enumerate(supports) if {a, b} <= support]
                    for a, b in gaps
                ]
                owner = {}

                def assign(gap, seen):
                    for label in options[gap]:
                        if label in seen:
                            continue
                        seen.add(label)
                        if label not in owner or assign(owner[label], seen):
                            owner[label] = gap
                            return True
                    return False

                if all(assign(j, set()) for j in range(len(gaps))):
                    return True
    return False


def check(edges):
    assert has_saturated_cycle(edges) == (component_excess(edges) >= 2), edges


if __name__ == "__main__":
    pairs = list(combinations(range(4), 2))
    count = 0
    for multiplicities in product(range(3), repeat=len(pairs)):
        check([e for e, m in zip(pairs, multiplicities) for _ in range(m)])
        count += 1
    rng = Random(642)
    for _ in range(80):
        pairs = list(combinations(range(rng.randrange(2, 7)), 2))
        check(rng.choices(pairs, k=rng.randrange(1, 14)))
        count += 1
    check([(0, 1)] * 3 + [(2, 3)] * 3)  # Two components of excess one.
    check([(0, 1)] * 4)  # One component of excess two.
    print(f"Verified the pair-link criterion on {count + 2} multigraphs.")
