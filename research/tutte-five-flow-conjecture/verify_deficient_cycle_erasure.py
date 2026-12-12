"""Check cycle erasure, the physical quotient and modular zero permissions."""

from itertools import combinations

from verify_private_bisection_paths import physical_supports


def components(edges, mask, n):
    neighbors = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        if mask & (1 << e):
            neighbors[u].append(v)
            neighbors[v].append(u)
    parts = []
    unused = set(range(n))
    while unused:
        vertices = [unused.pop()]
        for u in vertices:
            for v in neighbors[u]:
                if v in unused:
                    unused.remove(v)
                    vertices.append(v)
        parts.append(vertices)
    return parts, neighbors


def edge_union(shores, cuts):
    result = 0
    for shore in shores:
        result |= cuts[shore]
    return result


def bisection_data(edges, n, positive, cuts):
    deficits = [5 * (2 * (side & positive).bit_count() - side.bit_count()) - 3 * cut.bit_count()
                for side, cut in enumerate(cuts)]
    maximum = max(deficits)
    shores = {s for s, d in enumerate(deficits) if d == maximum}
    return maximum, shores


def all_subsets(indices):
    for length in range(len(indices) + 1):
        for group in combinations(indices, length):
            yield sum(1 << i for i in group)


def validate(edges):
    n = max(max(edge) for edge in edges) + 1
    all_edges = (1 << len(edges)) - 1
    all_vertices = (1 << n) - 1
    cuts = [sum(1 << i for i, (u, v) in enumerate(edges) if (side >> u ^ side >> v) & 1)
            for side in range(1 << n)]
    physical = physical_supports(edges)
    count = changed = repaired = permission_tests = 0
    for positive_sites in combinations(range(n), n // 2):
        positive = sum(1 << v for v in positive_sites)
        maximum, old = bisection_data(edges, n, positive, cuts)
        if maximum != 2:
            continue
        count += 1
        union = edge_union(old, cuts)
        parts, neighbors = components(edges, union, n)
        assert all(len(adj) <= 2 for adj in neighbors)
        cycles = [part for part in parts if all(len(neighbors[v]) == 2 for v in part)]
        if cycles:
            changed += 1
        for choice in all_subsets(list(range(len(cycles)))):
            toggled = sum(1 << v for j, vertices in enumerate(cycles) if choice & (1 << j)
                          for v in vertices)
            cycle_edges = sum(1 << i for i, (u, _) in enumerate(edges)
                              if union & (1 << i) and toggled & (1 << u))
            new_positive = positive ^ toggled
            maximum, new = bisection_data(edges, n, new_positive, cuts)
            assert maximum in (0, 2)
            if maximum == 0:
                new = set()
                assert 0 in physical[new_positive]
            assert new == {s for s in old if not cuts[s] & cycle_edges}
            if choice != (1 << len(cycles)) - 1:
                continue
            if not new:
                repaired += 1
                continue
            new_union = edge_union(new, cuts)
            parts, neighbors = components(edges, new_union, n)
            assert all(len(adj) <= 2 for adj in neighbors)
            assert all(any(len(neighbors[v]) < 2 for v in part) for part in parts)
            bags, _ = components(edges, all_edges ^ new_union, n)
            bag_of = {v: j for j, bag in enumerate(bags) for v in bag}
            left = right = all_vertices
            for s in old:
                left &= s
                right &= ~s
            source = bag_of[(left & -left).bit_length() - 1]
            sink = bag_of[(right & -right).bit_length() - 1]
            arcs = []
            for i, (u, v) in enumerate(edges):
                if new_union & (1 << i):
                    if not new_positive & (1 << u):
                        u, v = v, u
                    assert new_positive & (1 << u) and not new_positive & (1 << v)
                    assert bag_of[u] != bag_of[v]
                    arcs.append((bag_of[u], bag_of[v], 1 << i))
            sample = list(all_subsets(list(range(len(edges)) if n <= 8 else range(6))))
            sample += [new_union] + [1 << i for i in range(len(edges))]
            for allowed in sample:
                reachable = {source}
                while True:
                    before = len(reachable)
                    for u, v, edge in arcs:
                        if v in reachable:
                            reachable.add(u)
                        if u in reachable and allowed & edge:
                            reachable.add(v)
                    if len(reachable) == before:
                        break
                accepted = any(not (mask & ~allowed) for mask in physical[new_positive])
                assert (sink in reachable) == accepted
                permission_tests += 1
    return count, changed, repaired, permission_tests


def check_partial_erasure():
    # Two doubled triangles joined by their bridge. Insert a K3,3 along
    # two equally directed unit currents within their positive shores.
    edges = [(0, 2), (1, 2), (1, 2), (0, 3), (3, 4), (3, 5),
             (4, 5), (4, 5)]
    values = [1, 1, 3, 5, 1, -1, -1, -3]
    positive_sites = {0, 1, 5, 6, 7, 9}
    for u in range(6, 9):
        for v in range(9, 12):
            if (u, v) == (6, 9):
                continue
            if (u in positive_sites) != (v in positive_sites):
                value = 3 if u in positive_sites else -3
            else:
                value = -1
            edges.append((u, v))
            values.append(value)
    edges.extend(((1, 6), (9, 0)))
    values.extend((1, 1))
    divergence = [0] * 12
    for (u, v), value in zip(edges, values):
        divergence[u] += value
        divergence[v] -= value
    assert divergence == [5 if v in positive_sites else -5 for v in range(12)]
    positive = sum(1 << v for v in positive_sites)
    cuts = [sum(1 << i for i, (u, v) in enumerate(edges) if (side >> u ^ side >> v) & 1)
            for side in range(1 << 12)]
    maximum, old = bisection_data(edges, 12, positive, cuts)
    assert maximum == 2
    union = edge_union(old, cuts)
    parts, neighbors = components(edges, union, 12)
    cycles = [part for part in parts if all(len(neighbors[v]) == 2 for v in part)]
    assert len(cycles) == 1
    toggled = sum(1 << v for v in cycles[0])
    cycle_edges = sum(1 << e for e, (u, _) in enumerate(edges)
                      if union & (1 << e) and toggled & (1 << u))
    maximum, new = bisection_data(edges, 12, positive ^ toggled, cuts)
    assert maximum == 2 and 0 < len(new) < len(old)
    assert new == {side for side in old if not cuts[side] & cycle_edges}
    assert all(cuts[side] & (1 << 3) for side in new)
    return len(old), len(new)


def main():
    cube = [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < (u ^ bit)]
    split = [e for e in combinations(range(4), 2) if e != (0, 1)] + [(0, 4), (1, 4)]
    bridge = split + [(u + 5, v + 5) for u, v in split] + [(4, 9)]
    prism = [(i, (i + 1) % 5) for i in range(5)]
    prism += [(u + 5, v + 5) for u, v in prism] + [(i, i + 5) for i in range(5)]
    examples = {"cube": cube, "pentagonal prism": prism, "bridged cubic graph": bridge}
    for name, edges in examples.items():
        print(name, validate(edges))
    print("Partial erasure with a surviving physical bridge:", check_partial_erasure())


if __name__ == "__main__":
    main()
