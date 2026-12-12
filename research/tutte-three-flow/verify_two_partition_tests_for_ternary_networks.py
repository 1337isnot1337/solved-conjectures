"""Check mixed tree packing, selectable region edges, and arbitrary native demands."""
from functools import lru_cache
from itertools import combinations, product
from random import Random


def component_count(labels, edges):
    part = list(range(max(labels) + 1))
    for u, v in edges:
        a, b = part[labels[u]], part[labels[v]]
        if a != b:
            part = [a if x == b else x for x in part]
    return len(set(part))


def partitions(n):
    result = [(0,)]
    for _ in range(1, n):
        result = [p + (j,) for p in result for j in range(max(p) + 2)]
    return result


def packing_exists(capacities, layers):
    @lru_cache(None)
    def visit(level, remaining):
        if level == len(layers):
            return True
        for tree in layers[level]:
            if all(remaining[e] for e in tree):
                nxt = list(remaining)
                for e in tree:
                    nxt[e] -= 1
                if visit(level + 1, tuple(nxt)):
                    return True
        return False

    return visit(0, tuple(capacities))


def demand_count(n, physical_edges):
    possible = {(0,) * n}
    for u, v in physical_edges:
        updated = set()
        for b in possible:
            for s in (1, 2):
                c = list(b)
                c[u] = (c[u] + s) % 3
                c[v] = (c[v] - s) % 3
                updated.add(tuple(c))
        possible = updated
    return len(possible)


def check_configuration(banks, native_labels, physical_internal, native_order, trials):
    n = len(banks)
    pairs = list(combinations(range(n), 2))
    classes = len(set(banks))
    region_edges = [
        [e for e, (u, v) in enumerate(pairs) if banks[u] == banks[v] == i]
        for i in range(classes)
    ]
    region_edges = [choices for choices in region_edges if choices]
    all_internal = [pairs[e] for options in region_edges for e in options]
    partition_tests = []
    for p in partitions(n):
        cross = [e for e, (u, v) in enumerate(pairs) if p[u] != p[v]]
        split = sum(any(e in cross for e in choices) for choices in region_edges)
        parts = len(set(p))
        bank_parts = component_count(p, all_internal)
        partition_tests.append((cross, 2 * (parts - 1) + 4 * (bank_parts - 1),
                                4 * (parts - 1) - split))

    def tree_types(labels):
        size = len(set(labels)) - 1
        return [tree for tree in combinations(range(len(pairs)), size)
                if component_count(labels, [pairs[e] for e in tree]) == 1]

    label_trees = tree_types(tuple(range(n)))
    bank_trees = tree_types(banks)
    layers = [label_trees] * 2 + [bank_trees] * 4
    mixed_hits = wire_hits = native_checks = 0
    for capacities in trials:
        widths = [sum(capacities[e] for e in cross) for cross, _, _ in partition_tests]
        mixed = all(width >= test[1] for width, test in zip(widths, partition_tests))
        selectable = all(width >= test[2] for width, test in zip(widths, partition_tests))
        assert mixed == packing_exists(capacities, layers)
        direct = False
        for selected in product(*region_edges):
            available = list(capacities)
            for e in selected:
                available[e] += 1
            if packing_exists(available, [label_trees] * 4):
                direct = True
                break
        assert selectable == direct
        mixed_hits += mixed
        wire_hits += selectable
        if selectable or (mixed and sum(len(group)==1 for group in region_edges) <= 1):
            actual = list(physical_internal)
            for copies, (u, v) in zip(capacities, pairs):
                actual.extend([(native_labels[u], native_labels[v])] * copies)
            count = demand_count(native_order, actual)
            assert count == 3 ** (native_order - 1)
            native_checks += count
    return mixed_hits, wire_hits, native_checks


def main():
    rng = Random(375)
    samples = [tuple(rng.randrange(5) for _ in range(6)) for _ in range(100)]
    domains = [
        # The third site of the triangle has no wire. Its physical target is still tested.
        ((0, 0, 1), (0, 1, 3), [(0, 1), (1, 2), (2, 0)], 4,
         list(product(range(5), repeat=3))),
        ((0, 0, 0, 1), (0, 1, 2, 3), [(0, 1), (1, 2), (2, 0)], 4, samples),
        # Two disjoint triangles, each with an unoccupied label.
        ((0, 0, 1, 1), (0, 1, 3, 4),
         [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)], 6, samples),
    ]
    checks = [check_configuration(*domain) for domain in domains]
    print("Packing-rank instances:", sum(len(domain[-1]) for domain in domains))
    print("Mixed tree packings:", sum(row[0] for row in checks))
    print("Selectable four-tree packings:", sum(row[1] for row in checks))
    print("Physical balanced demands realized:", sum(row[2] for row in checks))


if __name__ == "__main__":
    main()
