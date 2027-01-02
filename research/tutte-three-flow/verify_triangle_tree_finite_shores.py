"""Replay socket redundancy and the separator/path assertions in the order bound."""

from collections import defaultdict
from itertools import combinations, product

from verify_triangle_tree_boundary_paths import triangle_trees


def totals(size):
    return {0} if size == 0 else ({1, 2} if size == 1 else {0, 1, 2})


def check_redundancy():
    # Under the seven-socket hypothesis these are the distinct attainable-total cases.
    options = [(0, 7), (7, 0), (1, 6), (6, 1), (3, 4)]
    apex = (0, 0, 1)
    count = 0
    for cells in product(options, repeat=3):
        split = [i for i in range(3) if all(cells[i])]
        redundant = True
        for t in range(3):
            available = [[b for b in totals(away) if (t - b) % 3 in totals(near)]
                         for near, away in cells]
            for away_totals in product(*available):
                if (sum(apex) * t - sum(away_totals)) % 3 == 0:
                    redundant = False
        predicted = False
        if len(split) == 1 and 1 in cells[split[0]]:
            bulk = [a - int(near <= 1) for a, (near, _) in zip(apex, cells)]
            predicted = sum(bulk) % 3 == 0
        assert predicted == redundant, cells
        count += 1
    return count


def path(adj, start, end):
    stack = [(start, [start])]
    while stack:
        v, route = stack.pop()
        if v == end:
            return route
        for w in adj[v]:
            if len(route) == 1 or w != route[-2]:
                stack.append((w, route + [w]))
    raise AssertionError('tree path not found')


def check_tree(faces, edges, colors):
    adj = defaultdict(list)
    for f, sites in enumerate(faces):
        for e in combinations(sorted(sites), 2):
            adj[e].append(f)
            adj[f].append(e)
    home = [next(f for f, sites in enumerate(faces) if v in sites) for v in range(len(colors))]
    for start, end in combinations(range(len(faces)), 2):
        route = path(adj, start, end)
        first, last = route[1], route[-2]
        separating_sites = set(first) | set(last)
        stack = [first]
        middle = {first, start, end}
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if w not in middle:
                    middle.add(w)
                    stack.append(w)
        middle_faces = {f for f in middle - {start, end} if isinstance(f, int)}
        if not middle_faces:
            continue
        sites = set.union(*(set(faces[f]) for f in middle_faces))
        assert len(middle_faces) == len(sites) - 2
        assert sum(u in sites and v in sites for u, v in edges) == 2 * len(sites) - 3
        assert all(home[v] in middle_faces for v in sites - separating_sites)
        assert all(u in separating_sites or v in separating_sites
                   for u, v in edges if (u in sites) != (v in sites))

    core = {v: [w for w in neighbors if isinstance(w, int) or len(adj[w]) > 1]
            for v, neighbors in adj.items() if isinstance(v, int) or len(neighbors) > 1}
    if len(core) == 1:
        return
    ends = [v for v in core if len(core[v]) != 2]
    for f in [v for v in ends if len(core[v]) == 1]:
        assert isinstance(f, int)
        assert any(sum(v in other for other in faces) == 1 for v in faces[f])
    chains = []
    for a, b in combinations(ends, 2):
        route = path(core, a, b)
        if all(len(core[v]) == 2 for v in route[1:-1]):
            chains.append(route)
    for color in range(3):
        owners = [v for v, c in enumerate(colors) if c == color]
        aux = defaultdict(list)
        for f in faces:
            apex = next(v for v in f if colors[v] == color)
            opposite = tuple(v for v in f if v != apex)
            aux[apex].append(opposite)
            aux[opposite].append(apex)
        for m in range(1, 1 << len(owners)):
            loaded = [v for i, v in enumerate(owners) if m & (1 << i)]
            exposed = {v for v in loaded if not any(v in path(aux, a, b)[1:-1]
                       for a, b in combinations((w for w in loaded if w != v), 2))}
            assert all(sum(home[v] in route for v in exposed) <= 2 for route in chains)


if __name__ == '__main__':
    patterns = check_redundancy()
    trees = 0
    for n in range(3, 8):
        for faces, edges, colors in triangle_trees(n):
            if max(sum(v in e for e in edges) for v in range(n)) <= 5:
                check_tree(faces, edges, colors)
                trees += 1
    print(f'{patterns} socket-total patterns and all separator and loaded-chain checks on {trees} trees passed')
