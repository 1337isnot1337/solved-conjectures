"""Check coherent circuit selection and the odd-strand residual on physical graphs."""

from itertools import product

from verify_balanced_ternary_strands import cage, subdivide
from verify_girth_twelve_cap_sections import adjacency, girth
from verify_ternary_pivot_fixture import CutTest, check_cyclic_connectivity
from verify_ternary_triple_restoration import divergence, integral_test


def fixture(move_site):
    """A six-wire join between two cages, each with two distant sites removed."""
    base = cage()
    graph = adjacency(126, base)
    removed = {0, 120}
    vertices = {v: i for i, v in enumerate(sorted(set(range(126)) - removed))}
    bank = [(vertices[u], vertices[v]) for u, v in base if u in vertices and v in vertices]
    ports = [vertices[v] for u in sorted(removed) for v in sorted(graph[u])]
    offset = len(vertices)
    seams = [(v, offset + v) for v in ports]
    old = 2 * offset
    native = bank + [(a + offset, b + offset) for a, b in bank] + seams
    locations = [edge for edge in seams[:5] for _ in range(2)]
    if move_site:
        locations[1] = (vertices[60], vertices[61])
    _, strands, ordinary = subdivide(old, native, locations)
    pairs = [edge for sites in strands for edge in zip(sites[::2], sites[1::2])]
    holes = [(old + 2 * i + 1, old + 2 * ((i + 1) % 5)) for i in range(5)]
    return old, ordinary, holes, pairs


def oriented_components(pairs, holes):
    neighbors = {v: [] for edge in holes for v in edge}
    for u, v in pairs + holes:
        neighbors[u].append(v)
        neighbors[v].append(u)
    remaining = set(neighbors)
    positions = {e: i for i, e in enumerate(holes)}
    circuits, paths = [], []
    while remaining:
        endpoints = [s for s in remaining if len(neighbors[s]) == 1]
        root = min(endpoints or remaining)
        walk = [root]
        while True:
            u = walk[-1]
            next_sites = [v for v in neighbors[u] if len(walk) == 1 or v != walk[-2]]
            if not next_sites:
                break
            v = next_sites[0]
            walk.append(v)
            if v == root:
                break
        remaining.difference_update(walk)
        steps = list(zip(walk, walk[1:]))
        signs = {i: 1 if e in steps else -1 for e, i in positions.items()
                 if e in steps or e[::-1] in steps}
        if walk[-1] != root:
            paths.append((walk[0], walk[-1], signs))
        else:
            directions = {1 if e in steps else -1 for e in pairs
                          if e in steps or e[::-1] in steps}
            # The order of a pair is its positive native direction.
            phases = tuple(directions) if len(directions) == 1 else (-1, 1)
            circuits.append((phases, signs))
    return circuits, paths


def terminal_cuts(order, ordinary, holes, pairs, paths):
    """Test the sufficient inequality even on disconnected shores in this fixture."""
    terminals = sorted({v for edge in holes for v in edge})
    test = CutTest(order, ordinary, 2, 7)
    cuts = []
    for bits in product((False, True), repeat=len(terminals)):
        inside = {v for v, b in zip(terminals, bits) if b}
        m = sum((a in inside) != (b in inside) for a, b in holes)
        if not m:
            continue
        cost = test.run(inside, set(terminals) - inside, 3 * m)
        if cost == 3 * m:
            continue
        assert cost % 3 == 0
        crossed = sum((a in inside) != (b in inside) for a, b in pairs)
        coefficients = tuple(int(a in inside) - int(b in inside) for a, b, _ in paths)
        cuts.append((cost // 3, m, crossed, coefficients))
    return cuts


def check(move_site):
    old, ordinary, holes, pairs = fixture(move_site)
    order = old + 2 * len(holes)
    edges = ordinary + holes
    graph = adjacency(order, edges)
    assert all(len(neighbors) == 3 for neighbors in graph)
    length = girth(graph, edges)
    assert length >= 6
    _, mincuts = check_cyclic_connectivity(graph, edges)
    unit = divergence(order, ordinary, [1] * len(ordinary))
    assert all(b % 3 == 0 for b in unit)
    target = [5 * (b // 3) for b in unit]
    feasible = {bits for bits in product((-1, 1), repeat=len(holes))
                if integral_test(order, ordinary, holes, bits, target, unit)}
    circuits, paths = oriented_components(pairs, holes)
    cuts = terminal_cuts(order, ordinary, holes, pairs, paths)
    paired_profiles = set()
    for q in product((-1, 1), repeat=len(paths)):
        if any(sum(x * y for x, y in zip(q, coeffs)) > max(0, cap - k)
               for cap, _, k, coeffs in cuts):
            continue
        for phases in product(*(allowed for allowed, _ in circuits)):
            values = [0] * len(holes)
            for phase, (_, signs) in zip(phases, circuits):
                for i, sign in signs.items():
                    values[i] = phase * sign
            for phase, (_, _, signs) in zip(q, paths):
                for i, sign in signs.items():
                    values[i] = phase * sign
            assert all(values)
            paired_profiles.add(tuple(values))
    assert paired_profiles and paired_profiles <= feasible
    if not move_site:
        assert len(paths) == 0 and len(circuits) == 1
        assert length == 10 and len(feasible) == 21
        assert paired_profiles == {(1,) * 5} and (-1,) * 5 not in feasible
        # The halfway placement itself is a bond, not merely a cut of cost 4.
        first_source, = (a for a, b in ordinary if b == old)
        side = first_source < old // 2
        inside = {v for v in range(old) if (v < old // 2) == side}
        inside.update(range(old, order, 2))
        support = adjacency(order, ordinary)
        for bank in (inside, set(range(order)) - inside):
            seen = {min(bank)}
            queue = list(seen)
            for v in queue:
                for w in (support[v] & bank) - seen:
                    seen.add(w)
                    queue.append(w)
            assert seen == bank
        assert sum(u in inside and v not in inside for u, v in ordinary) == 6
        assert not any(u not in inside and v in inside for u, v in ordinary)
        assert all((u in inside) != (v in inside) for u, v in holes)
    else:
        assert len(paths) == 1 and len(pairs) == 4
    print(f"{'Two odd strands' if move_site else 'All even strands'}: "
          f"{order} vertices, girth {length}, {mincuts} cyclic cut checks, "
          f"{len(feasible)}/32 physical signings, residual bits {len(paths)}, "
          f"certified signings {len(paired_profiles)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check(False)
    check(True)
