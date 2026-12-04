"""Test the native two-matching certificate and reconstruct its physical currents."""

from collections import Counter
from itertools import product

from verify_ternary_triple_restoration import divergence, integral_test


# Native vertices correspond, respectively, to Petersen vertices 2,4,5,6,7,9.
# All edges point from native sources to sinks.
CORE = [(0, 3), (0, 1), (0, 4), (2, 1), (5, 1),
        (2, 4), (2, 3), (5, 3), (5, 4)]
TWO_MATCHINGS = ((0, 3, 8), (1, 6, 8))
DIRTY = (0, 1, 3, 6)


def parity_join(order, edges, available, owners):
    """Return a join of the odd-multiplicity owner vertices, if one exists."""
    neighbors = [[] for _ in range(order)]
    for i in available:
        a, b = edges[i]
        neighbors[a].append((b, i))
        neighbors[b].append((a, i))
    odd = [owners.count(v) % 2 for v in range(order)]
    seen = set()
    selected = []
    for root in range(order):
        if root in seen:
            continue
        parent = {}
        queue = [root]
        seen.add(root)
        for v in queue:
            for w, i in neighbors[v]:
                if w not in seen:
                    parent[w] = v, i
                    seen.add(w)
                    queue.append(w)
        for v in reversed(queue[1:]):
            if odd[v]:
                w, i = parent[v]
                selected.append(i)
                odd[w] ^= 1
        if odd[root]:
            return None
    return selected


def pairings(sites):
    if not sites:
        yield []
        return
    a = sites[0]
    for i in range(1, len(sites)):
        for rest in pairings(sites[1:i] + sites[i+1:]):
            yield [(a, sites[i]), *rest]


def euler_signs(order, edges):
    """Orient each closed trail in an even multigraph."""
    neighbors = [[] for _ in range(order)]
    for i, (a, b) in enumerate(edges):
        neighbors[a].append((b, i, 1))
        neighbors[b].append((a, i, -1))
    assert all(len(row) % 2 == 0 for row in neighbors)
    signs = [0] * len(edges)
    for root in range(order):
        v = root
        while neighbors[v]:
            w, i, sign = neighbors[v].pop()
            if not signs[i]:
                signs[i] = sign
                v = w
                if not neighbors[v]:
                    assert v == root
        assert v == root
    assert all(signs) and not any(divergence(order, edges, signs))
    return signs


def make_instance(lengths):
    sizes = dict(zip(DIRTY, lengths))
    sites = []
    ordinary = []
    next_site = 6
    for i, (a, b) in enumerate(CORE):
        row = list(range(next_site, next_site + sizes.get(i, 0)))
        next_site += len(row)
        sites.append(row)
        ordinary.extend(zip([a, *row], [*row, b]))
    x0 = [sum(i in matching for matching in TWO_MATCHINGS) for i in range(len(CORE))]
    assert all({v for i in p for v in CORE[i]} == set(range(6))
               for p in TWO_MATCHINGS)
    slack = [i for i, row in enumerate(sites) if x0[i] > bool(row)]
    odd = [i for i, row in enumerate(sites) if len(row) % 2]
    for choices in product((0, 1), repeat=len(odd)):
        owners = {i: CORE[i][bit] for i, bit in zip(odd, choices)}
        join = parity_join(6, CORE, slack, list(owners.values()))
        if join is not None:
            break
    else:
        raise AssertionError("No parity-compatible native certificate")
    artificial, attachments = [], []
    for i, row in enumerate(sites):
        ordered = row[::-1] if owners.get(i) == CORE[i][0] else row
        artificial.extend(zip(ordered[::2], ordered[1::2]))
        if len(ordered) % 2:
            attachments.append((ordered[-1], owners[i]))
    return next_site, ordinary, sites, x0, owners, join, artificial + attachments


def check_pairing(instance, holes):
    order, ordinary, sites, x0, owners, join, auxiliary = instance
    native = [CORE[i] for i in join]
    signs = euler_signs(order, native + holes + auxiliary)
    x = x0.copy()
    for i, sign in zip(join, signs):
        x[i] += sign
    hole_signs = signs[len(join):len(join)+len(holes)]
    site_demand = divergence(order, holes, hole_signs)
    values = []
    for i, ((a, _), row) in enumerate(zip(CORE, sites)):
        start = x[i]
        if owners.get(i) == a:
            start += sum(site_demand[v] for v in row)
        strand_values = [start]
        for v in row:
            strand_values.append(strand_values[-1] - site_demand[v])
        assert all(0 <= y <= 3 for y in strand_values)
        values.extend(strand_values)
    unit = divergence(order, ordinary, [1] * len(ordinary))
    target = [5 * (v // 3) for v in unit]
    physical = [3 - 2 * y for y in values] + [-2 * s for s in hole_signs]
    assert all(x % 5 for x in physical)
    assert divergence(order, ordinary + holes, physical) == target
    assert integral_test(order, ordinary, holes, hole_signs, target, unit)


def perfect_matchings(vertices, graph):
    if not vertices:
        yield []
        return
    a = min(vertices)
    for b in graph[a] & vertices:
        for rest in perfect_matchings(vertices - {a, b}, graph):
            yield [(a, b), *rest]


def check_petersen():
    instance = make_instance((1, 1, 1, 1))
    order, ordinary, sites = instance[:3]
    holes = [(sites[0][0], sites[3][0]), (sites[1][0], sites[6][0])]
    check_pairing(instance, holes)
    graph = [set() for _ in range(order)]
    for a, b in ordinary + holes:
        graph[a].add(b)
        graph[b].add(a)
    factors = Counter()
    for matching in perfect_matchings(set(range(order)), graph):
        remaining = [row.copy() for row in graph]
        for a, b in matching:
            remaining[a].remove(b)
            remaining[b].remove(a)
        sizes = []
        todo = set(range(order))
        while todo:
            queue = [todo.pop()]
            for v in queue:
                for w in remaining[v] & todo:
                    todo.remove(w)
                    queue.append(w)
            sizes.append(len(queue))
        factors[tuple(sorted(sizes))] += 1
    assert factors == {(5, 5): 6}
    return holes


def native_transport(core, dirty, q):
    """Match nonnegative residual degree slots across the original core."""
    order = len(q)
    unit = divergence(order, core, [1] * len(core))
    used = divergence(order, core, [int(bool(row)) for row in dirty])
    demand = [2 * (v // 3) - d - charge for v, d, charge in zip(unit, used, q)]
    if any(v * b < 0 for v, b in zip(unit, demand)):
        return False
    neighbors = [[] for _ in range(order)]
    for a, b in core:
        neighbors[a].extend((b, i) for i in range(-demand[b]))
    matched = {}

    def augment(a, seen):
        for slot in neighbors[a]:
            if slot in seen:
                continue
            seen.add(slot)
            if slot not in matched or augment(matched[slot], seen):
                matched[slot] = a
                return True
        return False

    return all(augment(a, set()) for a in range(order) for _ in range(demand[a]))


def check_conflict_graph(instance, holes):
    """Compare the vertex-cover projection with every literal paired sign assignment."""
    from verify_even_ternary_strand_restoration import oriented_components

    order, ordinary, rows, _, owners, _, auxiliary = instance
    forward = set(ordinary)
    pairs = [(a, b) if (a, b) in forward else (b, a)
             for a, b in auxiliary if a >= 6 and b >= 6]
    row_at = {v: i for i, row in enumerate(rows) for v in row}
    circuits, paths = oriented_components(pairs, holes)
    conflicts = set()
    for _, ref in circuits:
        coeffs = divergence(order, holes, [ref.get(i, 0) for i in range(len(holes))])
        positive = {row_at[a] for a, _ in pairs if coeffs[a] == -1}
        negative = {row_at[a] for a, _ in pairs if coeffs[a] == 1}
        conflicts.update((a, b) for a in positive for b in negative)
    unit = divergence(order, ordinary, [1] * len(ordinary))
    target = [5 * (v // 3) for v in unit]
    separator = {a for a, b in conflicts if a == b}
    for a, b in sorted(conflicts):
        if a not in separator and b not in separator:
            separator.update((a, b))
    enumerated = sorted(separator)
    sections = 0
    for path_bits in product((-1, 1), repeat=len(paths)):
        open_signs = [0] * len(holes)
        for phase, (_, _, ref) in zip(path_bits, paths):
            for i, sign in ref.items():
                open_signs[i] = phase * sign
        coeffs = divergence(order, holes, open_signs)
        q = [0] * 6
        must = {row_at[a] for a, _ in pairs if coeffs[a] == 1}
        for i, owner in owners.items():
            at_source = owner == CORE[i][0]
            spare = rows[i][0 if at_source else -1]
            sign = coeffs[spare]
            assert abs(sign) == 1
            q[owner] += sign
            if sign * (1 if at_source else -1) == -1:
                must.add(i)
        projected = False
        for mask in range(1 << len(enumerated)):
            chosen = {e for j, e in enumerate(enumerated) if mask >> j & 1}
            excluded = separator - chosen
            if excluded & must or any(a in excluded and b in excluded for a, b in conflicts):
                continue
            cover = chosen | must
            for a, b in conflicts:
                if a in excluded:
                    cover.add(b)
                if b in excluded:
                    cover.add(a)
            assert all(a in cover or b in cover for a, b in conflicts)
            if native_transport(CORE, [i in cover for i in range(len(CORE))], q):
                projected = True
                break
        literal = False
        for cycle_bits in product((-1, 1), repeat=len(circuits)):
            signs = open_signs.copy()
            for phase, (_, ref) in zip(cycle_bits, circuits):
                for i, sign in ref.items():
                    signs[i] = phase * sign
            literal |= integral_test(order, ordinary, holes, signs, target, unit)
        assert literal == projected
        sections += 1
    return sections


def high_arity_host():
    from verify_balanced_ternary_strands import doubled_cage, subdivide
    from verify_girth_twelve_cap_sections import adjacency, girth
    from verify_ternary_pivot_fixture import check_cyclic_connectivity

    size, base = doubled_cage()
    edges = []
    for i, (a, b) in enumerate(base):
        twist = (i * i + i // 7 + 3 * (i // 13)) % 2
        for sheet in (0, 1):
            edges.append((a + size * sheet, b + size * (sheet ^ twist)))
    size *= 2
    separated = [(0, 1), (378, 127), (252, 253), (126, 379),
                 (498, 121), (497, 246), (496, 119), (482, 231)]
    actual = [separated[0]] * 7 + separated[1:]
    core, strands, ordinary = subdivide(size, edges, actual)
    owner = {v: b for (a, b), row in zip(core, strands) for v in row}
    holes = [(size+i, size+7+i) for i in range(7)]
    order = size + 14
    graph = adjacency(order, ordinary + holes)
    assert girth(graph, ordinary + holes) == 10
    _, certificates = check_cyclic_connectivity(graph, ordinary + holes)
    unit = divergence(order, ordinary, [1] * len(ordinary))
    target = [5 * (v // 3) for v in unit]
    for a, b, c, d in product((-1, 1), repeat=4):
        signs = [a, -a, b, -b, c, -c, d]
        q = [0] * size
        q[owner[size+6]] += d
        for (_, remote), sign in zip(holes, signs):
            q[owner[remote]] -= sign
        assert native_transport(core, strands, q)
        assert integral_test(order, ordinary, holes, signs, target, unit)
    assert not integral_test(order, ordinary, holes, [1]*7, target, unit)
    print(f"Seven-hole physical bond: {order} vertices, girth 10, "
          f"{certificates} cyclic cut checks, all 16 path directions restored")


def check_forced_violations():
    """Two source stars, each with six private alternating return paths."""
    from verify_even_ternary_strand_restoration import oriented_components

    size = 43
    centers = {0, 21}
    core = [(a, size + (a + shift) % size) for a in range(size) for shift in (0, 1, 3)]
    two_factor = {e for e in core if (e[1] - size - e[0]) % size in (0, 1)}
    near = [e for e in core if e[0] in centers]
    near_ends = {v for e in near for v in e}
    available = iter(e for e in core if e in two_factor and e[1] == size + e[0]
                     and near_ends.isdisjoint(e))
    paths = {}
    rows = {}
    order = 2 * size
    for edge in near:
        rows[edge] = list(range(order, order + 4))
        order += 4
        for pos in (0, 1):
            remote = [next(available) for _ in range(2)]
            paths[edge, pos] = remote
            for f in remote:
                rows[f] = list(range(order, order + 2))
                order += 2
    outward = {}
    holes = []
    for edge in near:
        sites = rows[edge]
        pattern = [1, -1, -1, 1] if edge in two_factor else [-1, -1, 1, 1]
        outward.update(zip(sites, pattern))
        for pos in (0, 1):
            prev = sites[pos]
            for remote in paths[edge, pos]:
                first, last = rows[remote]
                holes.append((prev, first))
                outward[first] = -outward[prev]
                outward[last] = -outward[first]
                prev = last
            holes.append((prev, sites[pos + 2]))
    pairs = [(a, b) for sites in rows.values() for a, b in zip(sites[::2], sites[1::2])]
    assert all(outward[a] == -outward[b] for a, b in holes)
    assert sum(outward[a] == outward[b] for a, b in pairs) == 2 * len(centers)
    ordinary, values = [], []
    for a, b in core:
        sites = rows.get((a, b), [])
        y = int((a, b) in two_factor)
        for left, right in zip([a, *sites], [*sites, b]):
            ordinary.append((left, right))
            values.append(y)
            if right != b:
                y -= outward[right]
        assert y == int((a, b) in two_factor)
    assert all(0 <= y <= 3 for y in values)
    signs = [outward[a] for a, _ in holes]
    unit = divergence(order, ordinary, [1] * len(ordinary))
    target = [5 * (charge // 3) for charge in unit]
    modular = [3 - 2*y for y in values] + [-2*s for s in signs]
    assert divergence(order, ordinary + holes, modular) == target
    assert integral_test(order, ordinary, holes, signs, target, unit)
    circuits, open_paths = oriented_components(pairs, holes)
    assert not open_paths and len(circuits) == 3 * len(centers)
    for phases in product((-1, 1), repeat=len(circuits)):
        signed = [0] * len(holes)
        for phase, (_, current) in zip(phases, circuits):
            for i, sign in current.items():
                signed[i] = phase * sign
        assert not integral_test(order, ordinary, holes, signed, target, unit)
    print(f"{len(centers)} source stars: all {2**len(circuits)} paired orientations fail, "
          f"explicit five-flow with {2*len(centers)} violated pairs")


def main():
    check_forced_violations()
    check_petersen()
    high_arity_host()
    checked = sections = 0
    for lengths in [(1, 1, 1, 1), (3, 1, 3, 1), (2, 2, 2, 2)]:
        instance = make_instance(lengths)
        order, ordinary = instance[:2]
        native_edges = {frozenset(e) for e in ordinary}
        for holes in pairings(list(range(6, order))):
            if any(frozenset(e) in native_edges for e in holes):
                continue
            check_pairing(instance, holes)
            sections += check_conflict_graph(instance, holes)
            checked += 1
    for k in [5, 12, 31]:
        instance = make_instance((2*k + 1, 1, 1, 1))
        _, _, sites = instance[:3]
        inserted = sites[0][:-1]
        holes = [(sites[0][-1], sites[3][0]), (sites[1][0], sites[6][0])]
        holes.extend(zip(inserted[:k], inserted[k:]))
        bank = set(inserted[:k])
        assert sum((a in bank) != (b in bank) for a, b in instance[1]) == 2
        assert sum((a in bank) != (b in bank) for a, b in holes) == k
        check_pairing(instance, holes)
    print(f"{checked} simple pairings, {sections} projected conflict-graph sections, "
          "three unbounded-arity family "
          "samples (5, 12, 31), and all six Petersen perfect matchings passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
