"""Compare affine covers by star patterns with two-edge classes of actual graphs."""

from collections import Counter
from itertools import combinations, product


def reachable(order, edges, start, omitted=()):
    found = {start}
    for _ in range(order):
        for i, (u, v) in enumerate(edges):
            if i not in omitted and (u in found or v in found):
                found.update((u, v))
    return found


def cycle_coordinates(order, edges):
    parent = {0: None}
    parent_edge = {}
    pending = [0]
    while pending:
        u = pending.pop()
        for i, e in enumerate(edges):
            if u not in e:
                continue
            v = e[1] if e[0] == u else e[0]
            if v not in parent:
                parent[v] = u
                parent_edge[v] = i
                pending.append(v)
    assert len(parent) == order
    tree = set(parent_edge.values())
    masks = [0] * len(edges)
    dimension = 0
    for i, edge in enumerate(edges):
        if i in tree:
            continue
        bit = 1 << dimension
        dimension += 1
        masks[i] = bit
        for v in edge:
            while parent[v] is not None:
                masks[parent_edge[v]] ^= bit
                v = parent[v]
    assert all(masks)
    return masks, dimension


def check(edges):
    order = 1 + max(v for e in edges for v in e)
    sites = tuple(range(order))
    characters, dimension = cycle_coordinates(order, edges)
    states = range(1 << dimension)
    space = (1 << len(states)) - 1
    classes = [set(sites) for _ in sites]
    for removed in combinations(range(len(edges)), 2):
        for v in sites:
            classes[v] &= reachable(order, edges, v, removed)

    observations = []
    by_value = []
    degrees = []
    for v in sites:
        star = [c for e, c in zip(edges, characters) if v in e]
        degrees.append(len(star))
        chars = tuple(sorted(set(star)))
        assert len(star) in (2, 3)
        observations.append(set(chars))
        patterns = {}
        for k in states:
            value = tuple((k & c).bit_count() % 2 for c in chars)
            patterns[value] = patterns.get(value, 0) | (1 << k)
        assert len(patterns) == 1 << (len(star) - 1)
        by_value.append([(dict(zip(chars, value)), mask)
                         for value, mask in patterns.items()])

    totals = Counter()
    for size in (2, 3, 4):
        for active in combinations(sites, size):
            if sum(4 - degrees[v] for v in active) != 4:
                continue
            for rows in product(*(by_value[v] for v in active)):
                union = 0
                for _, mask in rows:
                    union |= mask
                blocked = union == space
                pair_conflicts = [any(first[c] != second[c] for c in first.keys() & second.keys())
                                  for (first, _), (second, _) in combinations(rows, 2)]
                assert blocked == all(pair_conflicts)
                totals['patterns'] += 1
                if not blocked:
                    continue
                if size == 2:
                    assert observations[active[0]] == observations[active[1]]
                    totals['two binary sites'] += 1
                elif size == 3:
                    pair = [v for v in active if degrees[v] == 3]
                    assert len(pair) == 2
                    assert observations[pair[0]] == observations[pair[1]]
                    assert classes[pair[0]] == set(pair)
                    totals['one binary and two cubic sites'] += 1
                elif set.intersection(*(observations[v] for v in active)):
                    for v in active:
                        twins = {w for w in active if observations[v] == observations[w]}
                        assert len(twins) == 2 and classes[v] == twins
                    totals['two parallel-edge torsos'] += 1
                else:
                    pairs = [observations[u] & observations[v] for u, v in combinations(active, 2)]
                    assert all(len(p) == 1 for p in pairs) and len(set.union(*pairs)) == 6
                    assert all(classes[v] == set(active) for v in active)
                    totals['complete four-site torso'] += 1
    return totals


def robust_cubic_constraints(edges):
    order = 1 + max(v for edge in edges for v in edge)
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    if any(sum(v in e for e in edges) != 3 for v in range(order)):
        return 0
    full = (1 << order) - 1
    # A native orientation realizes exactly those protected sets contained in
    # its nonextreme sites, at the parity vector given by its indegrees.
    parities = [mask for mask in range(full + 1)
                if (mask.bit_count() - len(edges)) % 2 == 0]
    supported = {mask: set() for mask in parities}
    for word in range(1 << len(edges)):
        degrees = [0] * order
        for i, edge in enumerate(edges):
            degrees[edge[(word >> i) & 1]] += 1
        parity = sum((d % 2) << v for v, d in enumerate(degrees))
        good = sum((d in (1, 2)) << v for v, d in enumerate(degrees))
        supported[parity].add(good)
    for patterns in supported.values():
        for v in range(order):
            patterns.update(mask & ~(1 << v) for mask in tuple(patterns))
    universal = set.intersection(*supported.values())

    violations = set()
    for shore in range(full + 1):
        outside = full ^ shore
        count = 0
        while outside:
            component = outside & -outside
            while True:
                grown = component
                for ends in edge_masks:
                    if ends & component:
                        grown |= ends & outside
                if grown == component:
                    break
                component = grown
            count += 1
            outside ^= component
        width = sum((shore & ends).bit_count() == 1 for ends in edge_masks)
        if width < shore.bit_count() + 2 * count - 2:
            violations.add(shore)
    for protected in range(full + 1):
        passes = not any(shore & protected == shore for shore in violations)
        assert passes == (protected in universal)
    return full + 1


if __name__ == "__main__":
    complete = list(combinations(range(4), 2))
    theta_pair = [(0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (1, 3)]
    graphs = [complete, theta_pair, [(0, 1)] * 3]
    for original in (complete, theta_pair):
        # Replace one wire by a nontrivial two-contact cubic branch.
        tail, head = original[-1]
        branch = [(u + 4, v + 4) for u, v in complete if (u, v) != (0, 1)]
        graphs.append(original[:-1] + [(tail, 4), (5, head)] + branch)
    for n in (6, 8):
        graphs.append([(i, (i + 1) % n) for i in range(n)] +
                      [(i, i + n // 2) for i in range(n // 2)])
    for original in graphs[:3]:
        order = 1 + max(v for e in original for v in e)
        tail, head = original[-1]
        graphs.append(original[:-1] + [(tail, order), (order, order + 1),
                                       (order + 1, head)])
    total = Counter()
    protected_sets = 0
    for edges in graphs:
        total.update(check(edges))
        protected_sets += robust_cubic_constraints(edges)
    assert len(total) == 5 and all(total.values())
    print(f"{len(graphs)} bridgeless graphs, {total.pop('patterns')} affine star prescriptions")
    print(f"{protected_sets} protected sets compared across all native parity prescriptions")
    for label, count in sorted(total.items()):
        print(f"{count} native obstructions with {label}")
