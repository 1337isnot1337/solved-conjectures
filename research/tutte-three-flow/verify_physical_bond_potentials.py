"""Check the potential and overlap lemmas on all small connected simple graphs."""

from itertools import combinations


def components(neighbors, selected):
    remaining = set(selected)
    result = []
    while remaining:
        start = remaining.pop()
        block = {start}
        todo = [start]
        while todo:
            new = neighbors[todo.pop()] & remaining
            block.update(new)
            todo.extend(new)
            remaining.difference_update(new)
        result.append(block)
    return result


def homogeneous(neighbors, bank):
    colors = {}
    for start in bank:
        if start in colors:
            continue
        colors[start] = 0
        todo = [start]
        while todo:
            u = todo.pop()
            for v in neighbors[u] & bank:
                if v not in colors:
                    colors[v] = 1 - colors[u]
                    todo.append(v)
                elif colors[v] == colors[u]:
                    return False
    return len({colors[v] for v in bank if neighbors[v] - bank}) <= 1


def potential_exists(neighbors, bank):
    # A spanning tree expresses every p(v) as sign[v] * p(0) + shift[v].
    # A nontree edge either checks a constant or fixes twice p(0).
    sign = {0: 1}
    shift = {0: 0}
    twice_root = None
    todo = [0]
    while todo:
        u = todo.pop()
        for v in neighbors[u]:
            crossing = int((u in bank) != (v in bank))
            if v not in sign:
                sign[v] = -sign[u]
                shift[v] = crossing - shift[u]
                todo.append(v)
                continue
            rhs = crossing - shift[u] - shift[v]
            if sign[v] != sign[u]:
                if rhs:
                    return False
            else:
                required = rhs * sign[u]
                if twice_root is not None and twice_root != required:
                    return False
                twice_root = required
    return True


def check_graph(neighbors):
    sites = set(range(len(neighbors)))
    nonhomogeneous = []
    feasible = 0
    for size in range(1, len(sites)):
        for chosen in combinations(sites, size):
            bank = set(chosen)
            other = sites - bank
            if len(components(neighbors, bank)) != 1:
                continue
            if len(components(neighbors, other)) != 1:
                continue
            has_potential = potential_exists(neighbors, bank)
            left = homogeneous(neighbors, bank)
            right = homogeneous(neighbors, other)
            assert has_potential == (left or right)
            if has_potential:
                feasible += 1
                if not left:
                    assert not homogeneous(neighbors, sites)
                    nonhomogeneous.append(bank)
    disjoint = 0
    for first, second in combinations(nonhomogeneous, 2):
        if first & second or any(neighbors[v] & second for v in first):
            continue
        exterior = components(neighbors, sites - first - second)
        assert len(exterior) >= 2
        for block in exterior:
            boundary_vertices = set().union(*(neighbors[v] for v in block)) - block
            assert boundary_vertices & first and boundary_vertices & second
            assert len(components(neighbors, sites - block)) == 1
        disjoint += 1
    return feasible, disjoint


def check_deleted_edges():
    # Independently minimize the maximum potential on each retained component.
    cases = feasible = 0
    for order in range(2, 5):
        possible = list(combinations(range(order), 2))
        for graph_mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if graph_mask >> i & 1]
            graph = [set() for _ in range(order)]
            for u, v in edges:
                graph[u].add(v)
                graph[v].add(u)
            sites = set(range(order))
            if len(components(graph, sites)) != 1:
                continue
            for bits in range(1, 1 << (order - 1)):
                bank = {u for u in sites if bits >> u & 1}
                if any(len(components(graph, x)) != 1 for x in (bank, sites - bank)):
                    continue
                for retained in range(1 << len(edges)):
                    cases += 1
                    active = [e for i, e in enumerate(edges) if retained >> i & 1]
                    adj = [set() for _ in sites]
                    for u, v in active:
                        adj[u].add(v)
                        adj[v].add(u)
                    pieces = components(adj, bank) + components(adj, sites - bank)
                    f = len(edges) - len(active)
                    assert len(pieces) <= f + 2

                    # A direct spanning tree gives all possible site potentials.
                    a = {}
                    offset = {}
                    ok = True
                    for comp in components(adj, sites):
                        root = min(comp)
                        a[root], offset[root] = 1, 0
                        to_visit = [root]
                        while to_visit:
                            u = to_visit.pop()
                            for v in adj[u]:
                                if v not in a:
                                    cross = int((u in bank) != (v in bank))
                                    a[v], offset[v] = -a[u], cross - offset[u]
                                    to_visit.append(v)
                        roots = set()
                        for u, v in active:
                            if u not in comp:
                                continue
                            diff = int((u in bank) != (v in bank)) - offset[u] - offset[v]
                            if a[u] == a[v]:
                                roots.add(a[u] * diff)
                            elif diff:
                                ok = False
                        if len(roots) > 1:
                            ok = False
                        if not ok:
                            break
                        # x is twice the free root potential. If it is free, pick
                        # the value minimizing the largest doubled site magnitude.
                        choices = roots or range(-4 * order, 4 * order + 1)
                        best = min(max(abs(a[v] * x + 2 * offset[v]) for v in comp)
                                   for x in choices)
                        assert best <= 4 * (f + 2)
                    feasible += ok
    return cases, feasible


def run():
    graphs = shores = pairs = 0
    for order in range(2, 6):
        edges = list(combinations(range(order), 2))
        for mask in range(1 << len(edges)):
            neighbors = [set() for _ in range(order)]
            for bit, (u, v) in enumerate(edges):
                if mask & (1 << bit):
                    neighbors[u].add(v)
                    neighbors[v].add(u)
            if len(components(neighbors, range(order))) != 1:
                continue
            feasible, disjoint = check_graph(neighbors)
            graphs += 1
            shores += feasible
            pairs += disjoint
    # Two disjoint nonadjacent two-site intervals of the seven-cycle have
    # connected bipartite complements and a disconnected common exterior.
    neighbors = [{(i - 1) % 7, (i + 1) % 7} for i in range(7)]
    feasible, disjoint = check_graph(neighbors)
    assert disjoint > 0
    cases, with_potential = check_deleted_edges()
    print(f"{cases} graph/bond/deletion choices, {with_potential} feasible bounded potentials.")
    print(f"{graphs} labelled connected graphs; {shores} oriented feasible shores; "
          f"{pairs} disjoint nonadjacent pairs. Seven-cycle: {feasible} shores, "
          f"{disjoint} pairs.")


if __name__ == "__main__":
    run()
