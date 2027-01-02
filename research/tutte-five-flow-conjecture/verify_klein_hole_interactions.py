"""Compare the physical cut product with all integer unit-current restorations."""

from collections import Counter, deque
from itertools import combinations, product

from verify_six_flow_matching_repair import circulation_basis


def connected(vertices, links):
    reached = vertices & -vertices
    while True:
        old = reached
        for link in links:
            if link & reached:
                reached |= link & vertices
        if reached == old:
            return reached == vertices


def find_layouts(edges, n, limit):
    basis = circulation_basis(edges, n)
    masks = [sum(1 << i for i, x in enumerate(row) if x) for row in basis]
    even = [0]
    for mask in masks:
        even += [s ^ mask for s in even]
    full = (1 << len(edges)) - 1
    layouts = {}
    for z, w in combinations(even[1:], 2):
        holes = full ^ (z | w)
        if holes.bit_count() not in (2, 3) or holes in layouts:
            continue
        pairs = [edges[i] for i in range(len(edges)) if holes >> i & 1]
        if len(set(sum((list(pair) for pair in pairs), []))) != 2 * len(pairs):
            continue
        layouts[holes] = (z, w)
    return [item for k in (2, 3)
            for item in [(b, *layouts[b]) for b in sorted(layouts) if b.bit_count() == k][:limit]]


def oriented(support, edges, n):
    """Follow each circuit in the physical even support once."""
    sites = [[] for _ in range(n)]
    unused = set()
    values = [0] * len(edges)
    for i, (u, v) in enumerate(edges):
        if support >> i & 1:
            unused.add(i)
            sites[u].append(i)
            sites[v].append(i)
    while unused:
        start = min(unused)
        site = edges[start][0]
        i = start
        while i in unused:
            unused.remove(i)
            a, b = edges[i]
            values[i] = 1 if site == a else -1
            site = b if site == a else a
            i = next((j for j in sites[site] if j in unused), start)
    return values


def integer_extension(n, arcs, holes, signs):
    """Subtract the ordinary lower bounds, then send integer demand by max flow."""
    source, sink = n, n + 1
    capacity = [[0] * (n + 2) for _ in range(n + 2)]
    supply = [0] * n
    for u, v in arcs:
        capacity[u][v] += 3
        supply[u] -= 1
        supply[v] += 1
    for (u, v), sign in zip(holes, signs):
        supply[u] -= sign
        supply[v] += sign
    for u, demand in enumerate(supply):
        if demand > 0:
            capacity[source][u] = demand
        elif demand < 0:
            capacity[u][sink] = -demand
    while any(capacity[source]):
        prev = {source: source}
        queue = deque([source])
        while queue and sink not in prev:
            u = queue.popleft()
            for v, weight in enumerate(capacity[u]):
                if weight and v not in prev:
                    prev[v] = u
                    queue.append(v)
        if sink not in prev:
            return False
        v = sink
        while v != source:
            u = prev[v]
            capacity[u][v] -= 1
            capacity[v][u] += 1
            v = u
    return True


def check(n, edges, layouts):
    results = Counter()
    for holes_mask, z, w in layouts:
        holes = [edge for i, edge in enumerate(edges) if holes_mask >> i & 1]
        ordinary = [edge for i, edge in enumerate(edges) if not holes_mask >> i & 1]
        links = [(1 << u) | (1 << v) for u, v in ordinary]
        all_sites = (1 << n) - 1
        assert connected(all_sites, links)
        bonds = []
        for shore in range(1, 1 << (n - 1)):
            signs = tuple(((shore >> v) & 1) - ((shore >> u) & 1) for u, v in holes)
            if sum(abs(a) for a in signs) < 2:
                continue
            if connected(shore, links) and connected(shore ^ all_sites, links):
                bonds.append((shore, signs))
        groups = [{h} for h in range(len(holes))]
        highest = 0
        for shore, signs in bonds:
            touched = {i for i, x in enumerate(signs) if x}
            t = len(touched)
            m = sum((shore & link).bit_count() == 1 for link in links)
            if not any(m == 5*a-h for h in range(1, t) for a in range(1, h+1)):
                continue
            assert t != 2 or m + t == 6
            assert t != 3 or m + t in (6, 7, 11)
            highest = max(highest, t)
            joined = set().union(*(g for g in groups if g & touched))
            groups = [g for g in groups if not g & touched] + [joined]
        results['layouts'] += 1
        results['proper products'] += len(groups) > 1
        for reverse in (1, -1):
            # The first surviving color at a selected endpoint is made magnitude two.
            anchor = holes[0][0]
            near = next(i for i, pair in enumerate(edges)
                        if anchor in pair and not holes_mask >> i & 1)
            first = z if not z >> near & 1 else w if not w >> near & 1 else z ^ w
            second = z if z != first else w
            s, d = oriented(first, edges, n), oriented(second, edges, n)
            flow = [x + 2*reverse*y for x, y in zip(s, d)]
            assert abs(flow[near]) == 2
            arcs = [(u, v) if x > 0 else (v, u) for (u,v), x in zip(edges, flow) if x]
            cut_tests = []
            for shore, signs in bonds:
                a = sum((shore >> u & 1) and not (shore >> v & 1) for u, v in arcs)
                b = sum((shore >> v & 1) and not (shore >> u & 1) for u, v in arcs)
                cut_tests.append((signs, 4*a-b, 4*b-a))
            allowed = set()
            for row in product((-1, 0, 1), repeat=len(holes)):
                feasible = integer_extension(n, arcs, holes, row)
                by_cuts = all(-back <= sum(x*y for x, y in zip(row, sig)) <= out
                              for sig, out, back in cut_tests)
                assert by_cuts == feasible
                if feasible:
                    allowed.add(row)
                results['direct prescriptions'] += 1
            for row in product((-1, 0, 1), repeat=len(holes)):
                def restriction(indices):
                    return tuple(x if i in indices else 0 for i, x in enumerate(row))
                assert (row in allowed) == all(restriction(g) in allowed for g in groups)
                if highest <= 2:
                    assert (row in allowed) == all(
                        restriction(pair) in allowed for pair in combinations(range(len(holes)), 2))
            results['rejected prescriptions'] += 3**len(holes) - len(allowed)
            if highest <= 2:
                results['binary clause sectors'] += 1
            if n == 14 and all(len(g) <= 2 for g in groups) and len(holes) == 2:
                assert any(all(row) for row in allowed)
    return results



def chain_example(left):
    """Five four-cycles separate the pair in Petersen from the third zero in K4."""
    n_left = 10
    _, z, w = find_layouts(left, n_left, 1)[0]
    colors = [(1 if z >> i & 1 else 0) + (2 if w >> i & 1 else 0)
              for i in range(len(left))]
    opening = next(i for i, c in enumerate(colors) if c)
    a, b = left[opening]
    common = colors[opening]
    graph = [(u, v, c) for i, ((u, v), c) in enumerate(zip(left, colors)) if i != opening]
    cycle_colors = [c for c in (1, 2, 3) if c != common]
    for j in range(5):
        t = 10 + 4*j
        graph.extend([(a, t, common), (b, t+1, common)])
        graph.extend((t+i, t+(i+1) % 4, cycle_colors[i % 2]) for i in range(4))
        a, b = t+2, t+3
    # In K4 delete one edge for the seam and make its opposite edge the hole.
    # Select a nonzero closing edge so a true one-hole Klein flow restricts.
    right_edges = list(combinations(range(4), 2))
    right_colors = [0, 1, 1, 2, 2, 3]
    right_opening = right_edges.index((2, 3))
    relabel = {0: 0, 3: common, 1: cycle_colors[0], 2: cycle_colors[1]}
    graph += [(u+30, v+30, relabel[right_colors[i]]) for i, (u, v) in enumerate(right_edges)
              if i != right_opening]
    graph.extend([(a, 32, common), (b, 33, common)])
    pairs = [(u, v) for u, v, _ in graph]
    pins = [(u, v) for u, v, c in graph if not c]
    assert len(pins) == 3 and pins[-1] == (30, 31)
    degree = Counter(v for pair in pairs for v in pair)
    assert len(degree) == 34 and set(degree.values()) == {3}
    supports = [sum(1 << i for i, (_, _, c) in enumerate(graph) if c & bit)
                for bit in (1, 2)]
    sheets = [oriented(m, pairs, 34) for m in supports]
    for sheet in sheets:
        for vertex in range(34):
            assert sum(x*((u == vertex)-(v == vertex)) for (u,v), x in zip(pairs, sheet)) == 0
    flow = [a+2*b for a, b in zip(*sheets)]
    arcs = [(u, v) if x > 0 else (v, u) for (u, v), x in zip(pairs, flow) if x]
    allowed = {row for row in product((-1, 0, 1), repeat=3)
               if integer_extension(34, arcs, pins, row)}
    # A mixed bond must split each of five four-cycles, costing >=10 ordinary
    # edges. For two or three crossing pins (KP1) permits at most eight.
    for p, q, r in product((-1, 0, 1), repeat=3):
        assert ((p, q, r) in allowed) == ((p, q, 0) in allowed and (0, 0, r) in allowed)
    assert (0, 0, -1) in allowed and (0, 0, 1) in allowed
    print('34-vertex separated groups:', len(allowed), 'of 27 signed/zero prescriptions')



def star_example(n, graph):
    basis = circulation_basis(graph, n)
    even = [0]
    for vector in basis:
        support = sum(1 << i for i, x in enumerate(vector) if x)
        even += [m ^ support for m in even]
    full = (1 << len(graph)) - 1
    star = sum(1 << i for i, (u, v) in enumerate(graph) if 0 in (u, v))
    signs_count = Counter()
    for z, w in combinations(even, 2):
        if full ^ (z | w) != star:
            continue
        pins = [(0, u or v) for i, (u, v) in enumerate(graph) if star >> i & 1]
        for double, (_, neighbor) in enumerate(pins):
            j = next(i for i, pair in enumerate(graph) if neighbor in pair and not star >> i & 1)
            first = z if not z >> j & 1 else w if not w >> j & 1 else z ^ w
            second = z if first != z else w
            narrow, wide = oriented(first, graph, n), oriented(second, graph, n)
            for reverse in (-1, 1):
                f = [x + 2*reverse*y for x, y in zip(narrow, wide)]
                assert abs(f[j]) == 2
                arcs = [(u, v) if x > 0 else (v, u) for (u, v), x in zip(graph, f) if x]
                outcomes = sum(integer_extension(n, arcs, pins,
                               tuple(sign*(2 if i == double else -1) for i in range(3)))
                               for sign in (-1, 1))
                signs_count[outcomes] += 1
                if n == 18:
                    assert outcomes
    assert signs_count
    print(n, 'vertices, star sectors by feasible sign count:', dict(signs_count))


def run():
    petersen = [(i, (i+1) % 5) for i in range(5)]
    petersen += [(i+5, (i+2) % 5+5) for i in range(5)]
    petersen += [(i, i+5) for i in range(5)]
    heawood = [(i, 7+(i+j) % 7) for i in range(7) for j in (0, 1, 3)]
    for n, graph in [(10, petersen), (14, heawood)]:
        outcome = check(n, graph, find_layouts(graph, n, 8))
        assert outcome['layouts'] == 16
        print(n, 'vertices:', dict(outcome))
        if n == 10:
            star_example(n, graph)
    chain_example(petersen)
    # Insert a new star on an induced matching of the Heawood graph.
    chosen = {0: 15, 4: 16, 11: 17}
    star_host = [(a+1, b+1) for i, (a, b) in enumerate(heawood) if i not in chosen]
    for i, site in chosen.items():
        u, v = heawood[i]
        star_host.extend([(u+1, site), (v+1, site), (0, site)])
    neighbors = [sum(1 << (b if a == v else a) for a, b in star_host if v in (a, b))
                 for v in range(18)]
    assert all(not neighbors[a] & neighbors[b] for a, b in star_host)
    for shore in range(1, 1 << 17):
        if 4 <= shore.bit_count() <= 14:
            width = sum((neighbors[v] & ~shore).bit_count()
                        for v in range(18) if shore >> v & 1)
            assert width >= 6
    star_example(18, star_host)


if __name__ == '__main__':
    run()
