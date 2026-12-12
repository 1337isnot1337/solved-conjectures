"""Check rooted frontier exchanges using physical odd-current assignments."""

from collections import Counter, defaultdict, deque
from itertools import combinations

from verify_rooted_five_flow_signing_shores import odd_lift, rooted_lift
from verify_two_magnitude_charge_quotients import base


def reachable(arcs, start):
    seen = {start}
    todo = [start]
    while todo:
        u = todo.pop()
        for v in arcs[u]:
            if arcs[u][v] and v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def all_frontier_paths(cut, region):
    """List both relevant orders for each subpath; cap each cycle once."""
    adj = defaultdict(set)
    for u, v in cut:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(ns) <= 2 for ns in adj.values())
    for start in sorted(adj):
        stack = [(start,)]
        while stack:
            path = stack.pop()
            for nxt in adj[path[-1]]:
                if nxt == start and len(path) >= 4:
                    if start == min(path) and path[1] < path[-1]:
                        yield path + (start,)
                if nxt not in path:
                    new = path + (nxt,)
                    if start not in region or nxt in region:
                        yield new
                    stack.append(new)


def apply_exchange(old, path, region, vacancy, units=2):
    x, y = path[0], path[-1]
    cycle = x == y
    if not cycle and y in region and vacancy != y:
        return None
    if units == 1 and y not in region and vacancy != path[-2]:
        return None
    arcs = [row.copy() for row in old]
    if not cycle:
        # Reserve all path edges. The integral augmentations give the
        # residual network after sending the units elsewhere, with any
        # cancelling forward/backward uses removed automatically.
        for a, b in zip(path, path[1:]):
            arcs[a][b] = arcs[b][a] = 0
        for sent in range(units):
            parent = {x: None}
            queue = deque([x])
            while queue and y not in parent:
                u = queue.popleft()
                for v, cap in arcs[u].items():
                    if cap and v not in parent:
                        parent[v] = u
                        queue.append(v)
            if y not in parent:
                return sent
            v = y
            while v != x:
                u = parent[v]
                arcs[u][v] -= 1
                arcs[v][u] += 1
                v = u
    load = 2 if not cycle and x in region else 3
    for index, (a, b) in enumerate(zip(path, path[1:])):
        if units == 1 and x not in region and y not in region and index == len(path) - 2:
            load = 1
        u, v = (b, a) if a in region else (a, b)
        assert old[u][v] == 3 and old[v][u] == 0
        arcs[u][v], arcs[v][u] = 3 - load, load
        load = 5 - load
    return arcs


def check_graph(n, edges):
    s = 0
    ns = [set() for _ in range(n)]
    for u, v in edges:
        ns[u].add(v)
        ns[v].add(u)
    assert all(len(row) == 3 for row in ns)
    masks = [sum(1 << v for v in row) for row in ns]
    links = [e for e in edges if s not in e]
    records = []
    regions = {}
    for others in combinations(range(1, n), n // 2 - 1):
        positive = frozenset((s, *others))
        signs = [1 if v in positive else -1 for v in range(n)]
        capacity = [(9 - 5 * sign) // 2 - 2 * (v in ns[s])
                    for v, sign in enumerate(signs)]
        for vacancy in range(1, n):
            required = [3 * (3 - (v in ns[s])) - 2 * (k - (v == vacancy))
                        for v, k in enumerate(capacity)]
            required[s] = 0
            row = odd_lift(n, links, required)
            if row is None:
                continue
            arcs = [dict() for _ in range(n)]
            for (u, v), a in zip(links, row):
                arcs[u][v], arcs[v][u] = (3 + a) // 2, (3 - a) // 2
            region = reachable(arcs, vacancy)
            if positive not in regions:
                regions[positive] = region
                for index, edge in enumerate(edges):
                    assert rooted_lift(n, edges, masks, signs, s, index) == (
                        set(edge) - {s} <= region)
            assert region == regions[positive]
            cut = [e for e in links if len(region.intersection(e)) == 1]
            records.append((vacancy, arcs, region, cut, positive))

    largest = max(map(len, regions.values()))
    stats = Counter()
    sites = set(range(1, n))
    for vacancy, old, region, cut, positive in records:
        if vacancy not in positive:
            for u in (positive - region - {s}):
                new_signs = frozenset((positive - {u}) | {vacancy})
                remaining = sorted(sites - {u, vacancy})
                least, smallest_source = 10, sites.copy()
                for mask in range(1 << len(remaining)):
                    shore = {u} | {w for i, w in enumerate(remaining) if (mask >> i) & 1}
                    capacity = sum(c for a in shore for b, c in old[a].items() if b not in shore)
                    if capacity < least:
                        least, smallest_source = capacity, shore.copy()
                    elif capacity == least:
                        smallest_source.intersection_update(shore)
                if least <= 3:
                    assert new_signs not in regions
                    stats['infeasible swaps'] += 1
                elif least == 4:
                    assert regions[new_signs] == smallest_source
                    assert u in smallest_source and vacancy not in smallest_source
                    stats['vacancy transports'] += 1
                else:
                    assert region | {u} <= regions[new_signs]
                    stats['region-enlarging swaps'] += 1
        for path in all_frontier_paths(cut, region):
            if path[0] != path[-1] and path[-1] in region and vacancy != path[-1]:
                continue
            if path[0] != path[-1]:
                single = apply_exchange(old, path, region, vacancy, units=1)
                if isinstance(single, list):
                    x = path[0]
                    switched = {s}
                    for site in range(1, n):
                        occupied = sum(single[w][site] for w in single[site])
                        base_slots = occupied + (site == x) + 2 * (site in ns[s])
                        assert base_slots in (2, 7)
                        if base_slots == 2:
                            switched.add(site)
                    reached = reachable(single, x)
                    assert reached == regions[frozenset(switched)]
                    if x in region:
                        assert path[1] in reached
                    kind = ('W' if x in region else 'B') + ('W' if path[-1] in region else 'B')
                    stats[f'one route {kind}'] += 1
            stats['tests'] += 1
            new = apply_exchange(old, path, region, vacancy)
            if isinstance(new, int):
                if len(region) == largest:
                    stats[f'{new}-copy bottlenecks at maximum'] += 1
                continue
            assert len(region) < largest
            new_positive = {s}
            for v in range(1, n):
                slots = sum(new[w][v] for w in new[v]) + (v == vacancy)
                assert slots + 2 * (v in ns[s]) in (2, 7)
                if slots + 2 * (v in ns[s]) == 2:
                    new_positive.add(v)
            actual = reachable(new, vacancy)
            assert actual == regions[frozenset(new_positive)]
            assert region | set(path) <= actual and actual != region
            kind = 'cycle' if path[0] == path[-1] else (
                ('W' if path[0] in region else 'B') +
                ('W' if path[-1] in region else 'B'))
            stats[kind] += 1
            stats['longest'] = max(stats['longest'], len(path) - 1)
    return stats


def check_planted():
    adj = defaultdict(dict)
    for u, v, a in base():
        adj[u][v], adj[v][u] = a, -a
    central = [(u, v) for u in adj for v in adj[u] if u < v and u[-1] == v[-1] == 'p']
    assert len(adj) == 120 and len(central) == 4
    checks = Counter()
    for scalar in range(1, 5):
        signs = {}
        for v, row in adj.items():
            div = sum((0, 1, -3, 3, -1)[scalar * a % 5] for a in row.values())
            assert div in (-5, 5)
            signs[v] = div // 5
        for left in central:
            for s in left:
                if signs[s] < 0:
                    continue
                blocked = []
                for r in adj[s]:
                    limb = {r} | (set(adj[r]) - {s})
                    if any(signs[v] != -1 for v in limb):
                        continue
                    X = set(adj) - limb - {s}
                    d = sum(v not in X for u in X for v in adj[u])
                    j = len(X.intersection(adj[s]))
                    assert (d, j, sum(signs[v] for v in X)) == (6, 2, 2)
                    assert all(X.issuperset(right) for right in central if right != left)
                    blocked.append(limb)
                assert len(blocked) in (1, 2)
                if len(blocked) == 2:
                    assert blocked[0].isdisjoint(blocked[1])
                checks[len(blocked)] += 1
    assert checks == {1: 8, 2: 8}
    return checks


if __name__ == '__main__':
    cube = [(i, i ^ bit) for i in range(8) for bit in (1, 2, 4) if i < i ^ bit]
    petersen = ([(i, (i + 1) % 5) for i in range(5)] +
                [(5 + i, 5 + (i + 2) % 5) for i in range(5)] +
                [(i, 5 + i) for i in range(5)])
    two_triangles = [(0, 3), (0, 5), (0, 7), (1, 2), (1, 4), (1, 7),
                     (2, 3), (2, 7), (3, 6), (4, 5), (4, 6), (5, 6)]
    total = Counter()
    for name, n, graph in [('cube', 8, cube), ('Petersen', 10, petersen),
                           ('two triangles', 8, two_triangles)]:
        result = check_graph(n, graph)
        if name == 'Petersen':
            assert result['1-copy bottlenecks at maximum'] == 24
        print(name, dict(result))
        total.update(result)
    assert all(total[kind] for kind in ('BB', 'BW', 'WW', 'cycle'))
    assert all(total[f'one route {ends}'] for ends in ('BW', 'BB', 'WW'))
    assert all(total[k] for k in ('infeasible swaps', 'vacancy transports', 'region-enlarging swaps'))
    print('Planted negative limbs per positive-source scalar', dict(check_planted()))
