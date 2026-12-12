"""Verify the physical pairing on marked strands of a cubic ternary support."""

from collections import Counter
from itertools import combinations, product

from verify_girth_twelve_cap_sections import JUMPS, adjacency, girth
from verify_ternary_pivot_fixture import CutTest, check_cyclic_connectivity, component_sizes
from verify_ternary_triple_restoration import divergence, integral_test, small_cuts


def cage():
    return sorted({tuple(sorted((v, (v + jump) % 126)))
                   for v in range(126) for jump in (1, JUMPS[v % len(JUMPS)])})


def bipartite_orientation(order, edges):
    graph = adjacency(order, edges)
    colors = {0: 0}
    queue = [0]
    for u in queue:
        for v in graph[u]:
            if v not in colors:
                colors[v] = colors[u] ^ 1
                queue.append(v)
            assert colors[u] != colors[v]
    assert len(colors) == order
    return [(a, b) if colors[a] == 0 else (b, a) for a, b in edges]


def doubled_cage():
    edges = []
    for i, (a, b) in enumerate(cage()):
        voltage = (i * i + i // 5 + 3 * (i // 19)) % 2
        for sheet in (0, 1):
            edges.append((a + 126 * sheet, b + 126 * (sheet ^ voltage)))
    return 252, edges


def joined_cages():
    left = [(a - 1, b - 1) for a, b in cage() if a != 0]
    ports = [b - 1 for a, b in cage() if a == 0]
    seams = [(p, p + 125) for p in ports]
    return 250, left + [(a + 125, b + 125) for a, b in left] + seams, seams


def subdivide(order, edges, occurrences):
    """Site numbers start at order. Repetitions go from source to sink."""
    core = bipartite_orientation(order, edges)
    labels = {frozenset(e): i for i, e in enumerate(core)}
    strands = [[] for _ in core]
    for site, edge in enumerate(occurrences, order):
        strands[labels[frozenset(edge)]].append(site)
    ordinary = []
    for (a, b), sites in zip(core, strands):
        path = [a, *sites, b]
        ordinary.extend(zip(path, path[1:]))
    return core, strands, ordinary


def pair_sites(order, core, strands, cuts):
    incidents = [[] for _ in range(order)]
    for i, (a, b) in enumerate(core):
        incidents[a].append(i)
        incidents[b].append(i)
    loads = [sum(len(strands[i]) for i in incident) for incident in incidents]
    assert max(loads) <= 4
    candidates = {}
    for v, incident in enumerate(incidents):
        odd = [i for i in incident if len(strands[i]) % 2]
        if (loads[v], len(odd)) in ((3, 3), (4, 2)):
            for slot in (0, 1):
                candidates[v, slot] = odd
    matched = {}

    def augment(request, seen):
        for i in candidates[request]:
            if i in seen:
                continue
            seen.add(i)
            if i not in matched or augment(matched[i], seen):
                matched[i] = request
                return True
        return False

    assert all(augment(request, set()) for request in candidates)
    choice = {request: i for i, request in matched.items()}
    requests = [(choice[v, 0], choice[v, 1]) for v in range(order)
                if (v, 0) in candidates]
    owner = {i: request[0] for i, request in matched.items()}
    artificial = []
    spare = {}
    placed = {}
    for i, ((a, b), sites) in enumerate(zip(core, strands)):
        endpoint = owner.get(i, a)
        ordered = sites if endpoint == b else sites[::-1]
        placed.update((s, endpoint) for s in ordered)
        artificial.extend(zip(ordered[::2], ordered[1::2]))
        if len(ordered) % 2:
            spare[i] = ordered[-1]
    artificial.extend((spare[a], spare[b]) for a, b in requests)
    free = set(placed) - {s for e in artificial for s in e}
    banks = sorted((shore for shore, _ in cuts), key=int.bit_count)
    assert all((a & b) in (0, a, b) for a, b in combinations(banks, 2))
    for bank in [*banks, (1 << order) - 1]:
        eligible = sorted(s for s in free if bank >> placed[s] & 1)
        added = list(zip(eligible[::2], eligible[1::2]))
        artificial.extend(added)
        free.difference_update(s for e in added for s in e)
    assert not free
    return artificial, len(requests)


def pair_in_classes(order, core, strands, two_cuts):
    groups = {}
    for v in range(order):
        key = tuple((shore >> v) & 1 for shore in two_cuts)
        groups.setdefault(key, []).append(v)
    graph = adjacency(order, core)
    all_pairs = []
    request_count = 0
    for group in groups.values():
        ids = {v: i for i, v in enumerate(group)}
        torso = []
        lists = []
        for (a, b), sites in zip(core, strands):
            if a in ids and b in ids:
                torso.append((ids[a], ids[b]))
                lists.append(sites)
            elif (a in ids) != (b in ids):
                assert not sites
        remaining = set(range(order)) - ids.keys()
        while remaining:
            start = min(remaining)
            remaining.remove(start)
            queue = [start]
            owners = []
            for v in queue:
                for w in graph[v]:
                    if w in ids:
                        owners.append(ids[w])
                    elif w in remaining:
                        remaining.remove(w)
                        queue.append(w)
            assert len(owners) == 2 and owners[0] != owners[1]
            torso.append(tuple(owners))
            lists.append([])
        shores = [(shore, bd) for shore, bd in small_cuts(len(ids), torso, 3)
                  if 1 < shore.bit_count() < len(ids) - 1]
        assert all(bd.bit_count() == 3 for _, bd in shores)
        pairs, count = pair_sites(len(ids), torso, lists, shores)
        all_pairs.extend(pairs)
        request_count += count
    return all_pairs, request_count, len(groups)


def signed_profiles(holes, artificial):
    neighbors = {s: [] for edge in holes for s in edge}
    for a, b in holes + artificial:
        neighbors[a].append(b)
        neighbors[b].append(a)
    assert all(len(row) == 2 for row in neighbors.values())
    components = []
    signs = {}
    for root in neighbors:
        if root in signs:
            continue
        signs[root] = 1
        sites = [root]
        for a in sites:
            for b in neighbors[a]:
                if b not in signs:
                    signs[b] = -signs[a]
                    sites.append(b)
                assert signs[b] == -signs[a]
        components.append(sites)
    for phases in product((-1, 1), repeat=len(components)):
        result = {s: phase * signs[s] for phase, sites in zip(phases, components)
                  for s in sites}
        yield [result[a] for a, _ in holes]


def check(name, order, edges, occurrences, pair_indices, target_mobile, classes=1):
    core, strands, ordinary = subdivide(order, edges, occurrences)
    holes = [(order + a, order + b) for a, b in pair_indices]
    n = order + len(occurrences)
    graph = adjacency(n, ordinary + holes)
    assert len(holes) in (4, 5) and set(range(order, n)) == {s for e in holes for s in e}
    assert all(len(neighbors) == 3 for neighbors in graph)
    length = girth(graph, ordinary + holes)
    assert length >= 10
    _, certificates = check_cyclic_connectivity(graph, ordinary + holes)
    if len(holes) == 5:
        costs = CutTest(n, ordinary, 2, 7)
        inside = adjacency(n, ordinary)
        low = 0
        for positions in product((0, 1), repeat=5):
            sources = {e[i] for e, i in zip(holes, positions)}
            targets = {e[1 - i] for e, i in zip(holes, positions)}
            if costs.run(sources, targets, 15) < 15:
                val, least, greatest = costs.run(sources, targets, 15, extrema=True)
                # Directed costs are multiples of three. This sole shore below
                # 15 is disconnected in H, so it cannot be a relevant bond.
                assert val == 12 and least == greatest
                assert component_sizes(inside, least) == [2, 5]
                low += 1
        assert low == 2
    native = CutTest(order, core, 1, 1)
    expected_connectivity = 3 if classes == 1 else 2
    assert min(native.run({0}, {v}, 3) for v in range(1, order)) == expected_connectivity
    cut_data = list(small_cuts(order, core, 3))
    two_cuts = [shore for shore, bd in cut_data if bd.bit_count() == 2]
    cuts = [(shore, bd) for shore, bd in cut_data
            if bd.bit_count() == 3 and 1 < shore.bit_count() < order - 1]
    mobility = Counter()
    for _, bd in cuts:
        mobile = [sites for i, sites in enumerate(strands) if bd >> i & 1 and sites]
        mobility[len(mobile)] += 1
        if len(mobile) == 2:
            assert all(len(sites) == 1 for sites in mobile)
            assert frozenset((mobile[0][0], mobile[1][0])) in map(frozenset, holes)
    assert dict(mobility) == target_mobile
    artificial, requests, actual_classes = pair_in_classes(order, core, strands, two_cuts)
    assert actual_classes == classes
    unit = divergence(n, ordinary, [1] * len(ordinary))
    assert all(x % 3 == 0 for x in unit)
    target = [5 * (x // 3) for x in unit]
    realized = set()
    for signs in product((-1, 1), repeat=len(holes)):
        if integral_test(n, ordinary, holes, signs, target, unit):
            realized.add(signs)
    generated = [tuple(s) for s in signed_profiles(holes, artificial)]
    assert len(generated) == len(set(generated)) and set(generated) <= realized
    assert {tuple(-s for s in row) for row in generated} == set(generated)
    print(f"{name}: {n} physical vertices, girth {length}, {certificates} cyclic cut checks, "
          f"{classes} core classes, nontrivial three-cuts by mobile strands {dict(mobility)}, {requests} "
          f"branch pairs, {len(generated)} paired profiles among "
          f"{len(realized)}/{2**len(holes)} feasible")
    return requests, len(realized)


def main():
    order, edges = doubled_cage()
    # Three marks on one native strand and one on another of the same branch.
    requests, count = check("Consecutive spares", order, edges,
                            [(0, 1)] * 3 + [(0, 143)] +
                            [(36, 163), (48, 49), (95, 96), (126, 127),
                             (172, 173), (39, 106)],
                            [(i, 4 + i) for i in range(4)] + [(8, 9)], {})
    assert requests and count < 32
    order, edges, seams = joined_cages()
    marks = [(4, 5), (8, 61), (11, 12)]
    requests, count = check("Two mobile seam sites", order, edges,
                            [seams[0], seams[1], *marks,
                             *((a + 125, b + 125) for a, b in marks)],
                            [(0, 1), (2, 5), (3, 6), (4, 7)], {2: 1})
    assert count < 16
    bank = [e for e in cage() if e != (0, 1)]
    core = bank + [(a + 126, b + 126) for a, b in bank] + [(0, 126), (1, 127)]
    marks = [(5, 6), (9, 62), (12, 13), (21, 22)]
    _, count = check("Native two-edge cut", 252, core,
                     marks + [(a + 126, b + 126) for a, b in marks],
                     [(i, 4 + i) for i in range(4)], {0: 4}, classes=2)
    assert count == 14


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this checker with Python assertions enabled.")
    main()
