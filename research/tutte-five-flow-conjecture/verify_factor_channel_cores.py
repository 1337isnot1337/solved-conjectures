"""Check signed two-channel counts against direct F5 flows and find relaxed witnesses."""

from collections import Counter, defaultdict
from itertools import product
from functools import cache
from math import inf, prod

from verify_equivariant_cover_counts import tree_data


def fixture(rings, matching):
    factor = [(u, ring[(j + 1) % len(ring)])
              for ring in rings for j, u in enumerate(ring)]
    n = len(factor)
    assert sorted(v for ring in rings for v in ring) == list(range(n))
    assert sorted(v for edge in matching for v in edge) == list(range(n))
    return n, factor + matching


def flow_ok(n, edges, signs, currents):
    balance = [0] * n
    for (u, v), sign, x in zip(edges, signs, currents, strict=True):
        if not 0 < x < 5:
            return False
        balance[u] += x
        balance[v] -= sign * x
    return all(z % 5 == 0 for z in balance)


def direct_flows(n, edges, signs, tree):
    """Enumerate nonzero chord currents; solve successive tree leaves over F5."""
    _, order, parent, _, chords = tree
    result = defaultdict(set)
    for values in product(range(1, 5), repeat=len(chords)):
        currents = [0] * len(edges)
        balance = [0] * n
        for edge, x in zip(chords, values, strict=True):
            u, v = edges[edge]
            currents[edge] = x
            balance[u] += x
            balance[v] -= signs[edge] * x
        for v in reversed(order[1:]):
            u, edge = parent[v]
            coefficient = 1 if edges[edge][0] == v else -signs[edge]
            x = -coefficient * balance[v] % 5
            if not x:
                break
            currents[edge] = x
            balance[u] -= signs[edge] * coefficient * x
        else:
            if balance[0] % 5 == 0:
                assert flow_ok(n, edges, signs, currents)
                mask = sum(1 << i for i, x in enumerate(currents[:n]) if x in (2, 3))
                result[mask].add(tuple(currents))
    return result


def make_channels(n, edges, blue):
    """Paths retain their edge-by-edge direction; cycles carry their own current."""
    factor = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges[:n]):
        factor[u].append(i)
        factor[v].append(i)
    colors = [1 + ((blue >> i) & 1) for i in range(n)]
    marks = {v: colors[i] for v, (i, j) in enumerate(factor) if colors[i] == colors[j]}
    parts = []
    for color in (1, 2):
        stars = [[] for _ in range(n)]
        available = set()
        for i, (u, v) in enumerate(edges):
            if i >= n or colors[i] == color:
                available.add(i)
                stars[u].append(i)
                stars[v].append(i)

        def follow(start, edge, closed):
            at, steps = start, []
            while True:
                available.remove(edge)
                u, v = edges[edge]
                steps.append((edge, at == u))
                at = u + v - at
                if (closed and at == start) or (not closed and at in marks):
                    return color, None if closed else (start, at), steps
                others = [i for i in stars[at] if i in available]
                assert len(others) == 1
                edge = others[0]

        for v in marks:
            for edge in stars[v]:
                if edge in available:
                    parts.append(follow(v, edge, False))
        while available:
            edge = min(available)
            parts.append(follow(edges[edge][0], edge, True))
    return marks, parts


def reconstruct(edges, signs, parts, chosen):
    currents = [0] * len(edges)
    for (_, _, steps), x in zip(parts, chosen, strict=True):
        for edge, forward in steps:
            currents[edge] += x if forward else -signs[edge] * x
            x *= signs[edge]
    return tuple(x % 5 for x in currents)


def natural_flows(n, edges, signs, marks, parts):
    """Solve core sign equations by connected components, then restore every socket."""
    adj = {v: [] for v in marks}
    cycles = []
    for i, (color, ends, steps) in enumerate(parts):
        gain = prod(signs[edge] for edge, _ in steps)
        if ends is None:
            if gain == -1:
                return set()
            cycles.append(i)
            continue
        u, v = ends
        # The single red incidence at a blue-blue mark has opposite sign.
        sign_u = -1 if color == 1 and marks[u] == 2 else 1
        sign_v = -1 if color == 1 and marks[v] == 2 else 1
        transport = -gain * sign_u * sign_v
        adj[u].append((v, transport))
        adj[v].append((u, transport))

    phases, component = {}, {}
    count = 0
    for root in marks:
        if root in phases:
            continue
        phases[root], component[root] = 1, count
        queue = [root]
        for u in queue:
            for v, transport in adj[u]:
                phase = transport * phases[u]
                if v in phases:
                    if phases[v] != phase:
                        return set()
                else:
                    phases[v], component[v] = phase, count
                    queue.append(v)
        count += 1

    flows = set()
    for flip in product((-1, 1), repeat=count + len(cycles)):
        cycle_sign = dict(zip(cycles, flip[count:], strict=True))
        chosen = []
        for i, (color, ends, _) in enumerate(parts):
            if ends is None:
                sign = cycle_sign[i]
            else:
                u = ends[0]
                sign = phases[u] * flip[component[u]]
                if color == 1 and marks[u] == 2:
                    sign = -sign
            chosen.append(sign * color)
        currents = reconstruct(edges, signs, parts, chosen)
        assert flow_ok(n, edges, signs, currents)
        flows.add(currents)
    assert len(flows) == 2**(count + len(cycles))
    return flows


def relaxed_witness(n, edges, parts):
    choices = [(-color, color) if ends is None else (1, 2, 3, 4)
               for color, ends, _ in parts]
    signs = (1,) * len(edges)
    for chosen in product(*choices):
        currents = reconstruct(edges, signs, parts, chosen)
        if flow_ok(n, edges, signs, currents):
            return chosen, currents
    return None


def eliminated_witness(n, edges, parts):
    path_ids = [i for i, (_, ends, _) in enumerate(parts) if ends is not None]
    contacts = [[] for _ in edges[n:]]
    for i, (_, _, steps) in enumerate(parts):
        for e, forward in steps:
            if e >= n:
                contacts[e-n].append((i, 1 if forward else -1))
    # Each tuple forbids a simultaneous choice on one or two core paths.
    forbidden = set()
    paths = set(path_ids)
    forced = defaultdict(list)
    for ((i, a), (j, b)) in contacts:
        if i in paths and j in paths:
            for x in range(1, 5):
                forbidden.add((i, x, j, -a*b*x % 5))
        elif (i in paths) != (j in paths):
            path, circle = (i, j) if i in paths else (j, i)
            h = parts[circle][0]
            forced[circle].append((path, -a*b*h % 5))
    for neighbours in forced.values():
        for i, x in neighbours:
            for j, y in neighbours:
                forbidden.add((i, x, j, -y % 5))
    for values in product(range(1, 5), repeat=len(path_ids)):
        chosen = dict(zip(path_ids, values, strict=True))
        if any(chosen[i] == x and chosen[j] == y for i,x,j,y in forbidden):
            continue
        balance = [0] * n
        for i in path_ids:
            u, v = parts[i][1]
            balance[u] += chosen[i]
            balance[v] -= chosen[i]
        if any(x % 5 for x in balance):
            continue
        for c, (h, ends, _) in enumerate(parts):
            if ends is None:
                chosen[c] = -h if any(chosen[i] == x for i,x in forced[c]) else h
        currents = reconstruct(edges, [1]*len(edges), parts, [chosen[i] for i in range(len(parts))])
        assert flow_ok(n, edges, [1]*len(edges), currents)
        return currents
    return None


def core_stats(marks, parts, matching):
    adj = {v: [] for v in marks}
    circuits = 0
    for _, ends, _ in parts:
        if ends is None:
            circuits += 1
        else:
            u, v = ends
            adj[u].append(v)
            adj[v].append(u)
    seen = set()
    components = 0
    for v in marks:
        if v in seen:
            continue
        components += 1
        queue = [v]
        seen.add(v)
        for u in queue:
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    queue.append(w)
    double = [(v, w) for v, w in matching if v in marks and w in marks]
    compatible = all(marks[v] == marks[w] for v, w in double)
    return compatible, len(marks) + components + circuits - len(double)


def minimum_flip_cost(n, marks, parts, original, costs):
    """Metric closure on the equations failing for each choice of marked signs."""
    size = len(parts)
    distance = [[inf] * size for _ in parts]
    terminals = [[] for _ in costs]
    for i, (_, _, steps) in enumerate(parts):
        distance[i][i] = 0
        for e, _ in steps:
            if e >= n:
                terminals[e-n].append(i)
    for (i, j), weight in zip(terminals, costs, strict=True):
        distance[i][j] = distance[j][i] = min(distance[i][j], weight)
    for k in range(size):
        for i in range(size):
            for j in range(size):
                distance[i][j] = min(distance[i][j], distance[i][k] + distance[k][j])

    @cache
    def pair(odd):
        if not odd:
            return 0
        return min((distance[odd[0]][j] + pair(odd[1:i] + odd[i+1:])
                    for i, j in enumerate(odd[1:], start=1)), default=inf)

    best = inf
    for values in product((-1, 1), repeat=len(marks)):
        phases = dict(zip(marks, values, strict=True))
        odd = []
        for i, (h, ends, steps) in enumerate(parts):
            expected = 1
            if ends is not None:
                u, v = ends
                expected = -phases[u] * phases[v]
                if h == 1 and marks[u] != marks[v]:
                    expected = -expected
            actual = prod(original[e-n] for e, _ in steps if e >= n)
            if actual != expected:
                odd.append(i)
        best = min(best, pair(tuple(odd)))
    return best


def check_cost_and_rank():
    rings = [[0, 1, 2], [3, 4, 5]]
    n, edges = fixture(rings, [(0, 3), (1, 4), (2, 5)])
    rank = len(edges) - n + 1
    tree = tree_data(n, edges)
    by_sector = {}
    factor_product = {}
    for sector in product((1, -1), repeat=rank):
        signs = [1] * len(edges)
        for edge, sign in zip(tree[-1], sector, strict=True):
            signs[edge] = sign
        by_sector[sector] = set(direct_flows(n, edges, signs, tree))
        factor_product[sector] = (prod(signs[:3]), prod(signs[3:6]))
    by_matching = {target: set(direct_flows(n, edges, (1,)*n + target, tree))
                   for target in product((1, -1), repeat=len(edges)-n)}
    comparisons = 0
    for mask in range(1 << n):
        marks, parts = make_channels(n, edges, mask)
        support = [s for s, observed in by_sector.items() if mask in observed]
        compatible, codim = core_stats(marks, parts, edges[n:])
        if compatible:
            assert len(support) == 2**(rank-codim)
            offset = support[0]
            assert all(tuple(a*b*c for a,b,c in zip(offset, u, v, strict=True)) in support
                       for u in support for v in support)
        else:
            assert not support
        connected = any(u not in marks and v not in marks for u, v in edges[n:])
        components = [(0, 1)] if connected else [(0,), (1,)]
        mate = {u: v for a, b in edges[n:] for u, v in ((a, b), (b, a))}
        for prescribed in product((1, -1), repeat=len(rings)):
            feasible = compatible
            for region in components:
                sites = {v for i in region for v in rings[i]}
                blue_marks = sum(color == 2 and mate[v] not in marks and mate[v] in sites
                                 for v, color in marks.items())
                feasible &= prod(prescribed[i] for i in region) == (-1)**(len(sites)+blue_marks)
            actual = sum(factor_product[s] == prescribed for s in support)
            assert actual == (2**(rank-len(rings)-codim+len(components)) if feasible else 0)
        for costs in ((1, 1, 1), (0, 2, 5), (3, inf, 2)):
            for target in by_matching:
                direct = min((sum(cost for cost,a,b in zip(costs, target, other, strict=True)
                                  if a != b)
                              for other, observed in by_matching.items() if mask in observed),
                             default=inf)
                assert direct == minimum_flip_cost(n, marks, parts, target, costs)
                comparisons += 1
    print(f"Triangular prism: 64 affine supports, 256 factor restrictions, "
          f"{comparisons} exact flip costs.")


def checked_counts(n, edges, signs, systems, tree):
    direct = direct_flows(n, edges, signs, tree)
    for mask, (marks, parts) in systems.items():
        flows = natural_flows(n, edges, signs, marks, parts)
        assert flows == direct.get(mask, set()), (mask, signs)
    return direct


def check_k4():
    n, edges = fixture([[0, 1, 2, 3]], [(0, 2), (1, 3)])
    tree = tree_data(n, edges)
    systems = {mask: make_channels(n, edges, mask) for mask in range(1 << n)}
    sectors = {}
    raw = Counter()
    for signs in product((1, -1), repeat=len(edges)):
        direct = checked_counts(n, edges, signs, systems, tree)
        counts = (sum(map(len, direct.values())), len(direct))
        raw[counts] += 1
        # Vertex switches make every tree edge positive without changing magnitudes.
        phases = [1] * n
        for v in tree[1][1:]:
            w, edge = tree[2][v]
            phases[v] = phases[w] * signs[edge]
        key = tuple(phases[edges[i][0]] * signs[i] * phases[edges[i][1]] for i in tree[-1])
        assert sectors.setdefault(key, counts) == counts
    assert raw == {(24, 10): 8, (12, 4): 8, (0, 0): 48}
    assert sectors[1, 1, 1] == (24, 10) and sectors[-1, -1, -1] == (12, 4)
    print("K4: all 64 edge signings and 16 blue masks; 8 switching sectors.")
    print("  (flows, achievable masks): ordinary (24,10), all-negative chords (12,4), others (0,0).")


def one_rr_per_odd_ring(rings, marks):
    return (all(color == 1 for color in marks.values())
            and all(sum(v in marks for v in ring) == len(ring) % 2 for ring in rings))


def check_rings(name, rings, matching, expected_total, expected_natural, expected_relaxed):
    n, edges = fixture(rings, matching)
    tree = tree_data(n, edges)
    systems = {mask: make_channels(n, edges, mask) for mask in range(1 << n)}
    ordinary = checked_counts(n, edges, (1,) * len(edges), systems, tree)
    assert sum(map(len, ordinary.values())) == expected_total
    marked = {mask: row for mask, row in systems.items() if one_rr_per_odd_ring(rings, row[0])}
    counts = Counter(len(ordinary.get(mask, ())) for mask in marked)
    assert counts == expected_natural
    ordinary_currents = set().union(*ordinary.values())
    rescued = {}
    for mask, (_, parts) in marked.items():
        reduced = eliminated_witness(n, edges, parts)
        assert reduced is None or reduced in ordinary_currents
        if mask in ordinary:
            assert reduced is not None
            continue
        witness = relaxed_witness(n, edges, parts)
        assert bool(witness) == bool(reduced)
        if witness:
            starts, currents = witness
            assert currents in ordinary_currents
            assert all(abs(x) == color for x, (color, ends, _) in zip(starts, parts, strict=True)
                       if ends is None)
            rescued[mask] = witness
    assert len(rescued) == expected_relaxed
    print(f"{name}: {expected_total} direct ordinary flows; {len(ordinary)}/{1 << n} rim masks; "
          f"{len(marked)} one-RR patterns with flow counts {dict(sorted(counts.items()))}; "
          f"{len(rescued)} failures rescued.")
    if name == "pentagonal prism":
        assert set(marked[298][0]) == {0, 7}
        assert rescued[298] == ((1, 1, 2, 4, 2), (1, 4, 3, 2, 4, 4, 1, 2, 3, 1, 3, 2, 1, 1, 3))
        print("  blue edge mask 298, RR marks 0,7; (path starts, physical currents):", rescued[298])
    return n, edges, tree, marked, ordinary


def check_petersen():
    spokes = [(v, v + 5) for v in range(5)]
    n, edges, tree, marked, ordinary = check_rings(
        "Petersen", [[0, 1, 2, 3, 4], [5, 7, 9, 6, 8]], spokes, 240, {0: 5, 2: 20}, 0)
    assert Counter(map(len, ordinary.values())) == {2: 120}
    assert {tuple(marks) for mask, (marks, _) in marked.items() if mask not in ordinary} == set(spokes)
    achievable = Counter()
    census = Counter()
    total_flows = 0
    for sector in product((1, -1), repeat=len(tree[-1])):
        signs = [1] * len(edges)
        for edge, sign in zip(tree[-1], sector, strict=True):
            signs[edge] = sign
        flows = checked_counts(n, edges, signs, marked, tree)
        total_flows += sum(map(len, flows.values()))
        counts = [len(flows.get(mask, ())) for mask in marked]
        achievable[sum(x > 0 for x in counts)] += 1
        census.update(counts)
    assert achievable == {0: 37, 5: 6, 7: 10, 8: 10, 20: 1}
    assert census == {0: 1400, 2: 160, 4: 40} and total_flows == 3564
    print("  Petersen: all 64 switching sectors, 1,600 marked systems; "
          "1,400 have zero flows, 160 have two and 40 have four.")


if __name__ == "__main__":
    check_k4()
    check_cost_and_rank()
    check_rings("triangular prism", [[0, 1, 2], [3, 4, 5]], [(i, i + 3) for i in range(3)],
                48, {2: 6, 4: 3}, 0)
    check_rings("pentagonal prism", [list(range(5)), list(range(5, 10))],
                [(i, i + 5) for i in range(5)], 360, {0: 10, 2: 10, 16: 5}, 10)
    check_petersen()
