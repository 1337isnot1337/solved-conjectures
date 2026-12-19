#!/usr/bin/env python3
"""Enumerate a small specialization of the unit and active-slot rules."""

from itertools import combinations, product


def graph():
    # Two data units 0,1. Units 2,3 are in layer one. Unit 4 is in
    # layer two and unit 5 in layer three. Each group has a one-edge path.
    # Each active slot uses a direct target label. There are no hash collisions.
    # Store (group, mode, slot, target, ((marking layer, free value), ...)).
    vertices = []
    for data in range(2):
        for left, right in product(range(2), repeat=2):
            vertices.append((data, 0, 0, None, ((1, left), (2, right))))
    layers = {2: 1, 3: 1, 4: 2, 5: 3}
    for group, layer in layers.items():
        targets = {1: range(2), 2: range(4), 3: [4]}[layer]
        for value in range(2):
            variant = ((layer + 1, value),) if layer != 3 else ()
            vertices.append((group, 0, 0, None, variant))
            for slot, target in product(range(2), targets):
                vertices.append((group, 1, slot, target, variant))

    def excludes(v, u):
        g, mode, slot, target, _ = v
        return mode and target == u[0] and (layers[g], slot) in u[4]

    def conflict(v, u):
        g, active, slot, target, _ = v
        if g == u[0]:
            return active != u[1] or slot == u[2] or target != u[3]
        # Equal targets on first tests are incompatible. Other interactions
        # between groups are all variant markings.
        if active and u[1] and slot == u[2] == 0 and target == u[3]:
            return True
        return excludes(v, u) or excludes(u, v)

    return [
        sum(1 << j for j, u in enumerate(vertices) if not conflict(v, u))
        for v in vertices
    ]


def enumerate_optima(compatible):
    best = 0
    sets = []

    def visit(options, chosen):
        nonlocal best, sets
        size = chosen.bit_count()
        if size > best:
            best, sets = size, []
        if size == best:
            sets.append(chosen)
        while options and options.bit_count() + size >= best:
            bit = options & -options
            options ^= bit
            visit(options & compatible[bit.bit_length() - 1], chosen | bit)

    visit((1 << len(compatible)) - 1, 0)
    return best, sets


def run():
    edges = graph()
    assert all(not ((row >> i) & 1) for i, row in enumerate(edges))
    for i, j in combinations(range(len(edges)), 2):
        assert (edges[i] >> j) & 1 == (edges[j] >> i) & 1
    a, optima = enumerate_optima(edges)
    assert a == 6 and len(set(optima)) == len(optima) == 45248
    all_sets = (1 << len(optima)) - 1
    cover = []
    for i in range(len(edges)):
        cover.append(sum(1 << j for j, mask in enumerate(optima) if mask >> i & 1))
    print("Graph order", len(edges), "alpha", a, "optimum count", len(optima))
    # Checking all 5-subsets also covers smaller deletions by extension.
    uncovered = [all_sets ^ mask for mask in cover]

    def count_ok(candidates, first, left):
        if left == 1:
            assert all(candidates & uncovered[i] for i in range(first, len(edges)))
            return len(edges) - first
        return sum(
            count_ok(candidates & uncovered[i], i + 1, left - 1)
            for i in range(first, len(edges) - left + 1)
        )

    tested = count_ok(all_sets, 0, 5)
    assert tested == 2598960
    witness = tuple(range(len(edges) - 6, len(edges)))
    missed = all_sets
    for v in witness:
        missed &= uncovered[v]
    assert not missed
    print("Survives all", tested, "five-sets. Transversal", witness)


if __name__ == "__main__":
    run()
