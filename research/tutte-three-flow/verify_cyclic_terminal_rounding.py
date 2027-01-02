"""Check cyclic ternary lifts against physical orientations on small graphs."""

from itertools import combinations, permutations, product


def degree_list(n, edges):
    degree = [0] * n
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
    return degree


def connected(n, edges, shore):
    if not shore:
        return False
    seen = {next(iter(shore))}
    pending = list(seen)
    while pending:
        v = pending.pop()
        for a, b in edges:
            if a == v or b == v:
                other = b if a == v else a
                if other in shore and other not in seen:
                    seen.add(other)
                    pending.append(other)
    return seen == shore


def enumerate_bonds(n, edges):
    sites = set(range(n))
    bonds = []
    for mask in range(1, 1 << n, 2):
        shore = {v for v in sites if mask & (1 << v)}
        if connected(n, edges, shore) and connected(n, edges, sites - shore):
            width = sum((a in shore) != (b in shore) for a, b in edges)
            bonds.append((shore, width))
    return bonds


def orientation_vectors(n, edges):
    attainable = set()
    for signs in product((-1, 1), repeat=len(edges)):
        d = [0] * n
        for sign, (a, b) in zip(signs, edges):
            d[a] += sign
            d[b] -= sign
        attainable.add(tuple(d))
    return attainable


def cyclic_lift(n, degree, order, residues, origin):
    total = origin + (-origin) % 6
    d = [0] * n
    values = [total]
    for v, z in zip(order, residues):
        increment = z if (z - degree[v]) % 2 == 0 else z + 3
        new_total = origin + (total + increment - origin) % 6
        d[v] = new_total - total
        total = new_total
        values.append(total)
    assert values[0] == values[-1]
    return tuple(d), max(values) - min(values)


def runs(order, shore):
    return sum(order[i] in shore and order[i - 1] not in shore for i in range(len(order)))


def crossing_paths(n, edges, order):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)

    def paths(v, end, used):
        if v == end:
            yield used
        else:
            for next_v in neighbors[v] - used:
                yield from paths(next_v, end, used | {next_v})

    for a, b, c, d in combinations(order, 4):
        for first in paths(a, c, {a}):
            if b not in first and d not in first and any(paths(b, d, first | {b})):
                return True
    return False


def check_graph(n, edges, orders):
    degree = degree_list(n, edges)
    bonds = enumerate_bonds(n, edges)
    exact = orientation_vectors(n, edges)
    checked = certified = rejected = 0
    for order in orders:
        run_data = [(shore, width, runs(order, shore)) for shore, width in bonds]
        assert crossing_paths(n, edges, order) == any(r >= 2 for _, _, r in run_data)
        for residues in product(range(3), repeat=len(order)):
            if sum(residues) % 3:
                continue
            for phase in range(6):
                d, w = cyclic_lift(n, degree, order, residues, phase)
                feasible = True
                for shore, width, r in run_data:
                    load = abs(sum(d[v] for v in shore))
                    assert load <= w * r and (load - width) % 2 == 0
                    if load > width:
                        assert w * r >= width + 2
                        feasible = False
                assert (d in exact) == feasible
                checked += 1
                rejected += not feasible
                if all(width >= w * r - 1 for _, width, r in run_data):
                    assert feasible
                    certified += 1
    return checked, certified, rejected


def all_four_vertex_graphs():
    pairs = tuple(combinations(range(4), 2))
    totals = [0, 0, 0]
    graph_count = 0
    for mask in range(1, 1 << len(pairs)):
        edges = [edge for i, edge in enumerate(pairs) if mask & (1 << i)]
        if not connected(4, edges, set(range(4))):
            continue
        degree = degree_list(4, edges)
        orders = []
        for count in range(1, 5):
            for terminals in combinations(range(4), count):
                if any(degree[v] % 2 for v in range(4) if v not in terminals):
                    continue
                orders.extend(
                    (terminals[0],) + tail for tail in permutations(terminals[1:])
                    if len(tail) < 2 or tail[0] < tail[-1]
                )
        for i, amount in enumerate(check_graph(4, edges, orders)):
            totals[i] += amount
        graph_count += 1
    return graph_count, totals


def examples():
    # Four disk terminals, arbitrarily prescribed; the center is Eulerian.
    rim = [(i, (i + 1) % 4) for i in range(4)]
    disk = rim * 2 + [(i, 4) for i in range(4)]
    assert min(width for _, width in enumerate_bonds(5, disk)) == 4
    total, _, failed = check_graph(5, disk, [tuple(range(4))])
    assert total == 6 * 27 and failed == 0

    # The three-edge-connected disk example has a balanced, unattainable trace.
    rim = [(i, (i + 1) % 6) for i in range(6)]
    triangle = [(6, 7), (7, 8), (8, 6)]
    sharp = rim + triangle + [(i, 6 + i // 2) for i in range(6)]
    assert min(width for _, width in enumerate_bonds(9, sharp)) == 3
    exact = orientation_vectors(9, sharp)
    bad = (1,) * 6 + (0,) * 3
    assert all(tuple(x % 3 for x in d) != bad for d in exact)

    # With both opposite square faces marked, each bond in the plane cube
    # satisfies the face-by-face alternation bound.
    cube = [(i, i ^ (1 << j)) for i in range(8) for j in range(3) if not i & (1 << j)]
    face_orders = ((0, 1, 3, 2), (4, 5, 7, 6))
    cube_bonds = enumerate_bonds(8, cube)
    both = 0
    for shore, _ in cube_bonds:
        counts = [runs(order, shore) for order in face_orders]
        assert sum(counts) <= sum(x > 0 for x in counts)
        both += all(counts)
    assert both
    return total, len(cube_bonds), both


def odd_modulus_example(q):
    outer = [(i, (i + 1) % (2 * q)) for i in range(2 * q)]
    inner = [(2 * q + i, 2 * q + (i + 1) % q) for i in range(q)]
    spokes = [(i, 2 * q + i // 2) for i in range(2 * q)]
    edges = (outer + inner) * (q - 2) + spokes
    degrees = degree_list(3 * q, edges)
    for index, degree in enumerate(degrees):
        target = int(index < 2 * q)
        assert [d for d in range(-degree, degree + 1, 2) if d % q == target] == [target]
    # Any proper shore or its complement contains vertex zero.
    width = min(sum(((S >> a) ^ (S >> b)) & 1 for a, b in edges)
                for S in range(1, (1 << (3 * q)) - 1, 2))
    assert width == 2 * q - 3
    return width


if __name__ == "__main__":
    graphs, (trials, certified, rejected) = all_four_vertex_graphs()
    print(f"{graphs} graphs, {trials:,} exact cyclic lifts, {certified:,} certified by width, "
          f"{rejected:,} rejected by a physical bond")
    disk_trials, cube_tests, split_both = examples()
    print(f"{disk_trials} positive disk lifts, sharp six-terminal obstruction, "
          f"{cube_tests} two-face bond tests ({split_both} split both faces)")
    print(f"Sharp unit-current obstruction modulo five has width {odd_modulus_example(5)}.")
