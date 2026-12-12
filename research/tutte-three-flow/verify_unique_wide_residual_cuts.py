"""Check the fixed-flow refutations using physical arcs and unit capacities."""

from collections import defaultdict

from verify_homogeneous_private_bonds import connectivity_at_least


def add_cycle(arcs, sites):
    arcs.extend(zip(sites, sites[1:] + sites[:1]))


def undirected(arcs):
    graph = defaultdict(set)
    for u, v in arcs:
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    return dict(graph)


def check_compatible_orientation(graph, colors):
    # Assign each physical edge to a free tail slot at one of its endpoints.
    occupied = {v: set() for v in graph}
    quota = {v: (4 if colors[v] == 0 else 1) for v in graph}

    def assign(edge, visited):
        for v in edge:
            if v in visited:
                continue
            visited.add(v)
            if len(occupied[v]) < quota[v]:
                occupied[v].add(edge)
                return True
            for old in list(occupied[v]):
                if assign(old, visited):
                    occupied[v].remove(old)
                    occupied[v].add(edge)
                    return True
        return False

    for u, neighbors in graph.items():
        for v in neighbors:
            if u < v:
                assert assign((u, v), set())
    assert all(len(occupied[v]) == quota[v] for v in graph)


def common_checks(arcs, groups, roots, splices, width, bins, bin_count, reach):
    u, v = roots
    original = undirected(arcs + [(u, v)])
    assert all(len(nbrs) == 5 for nbrs in original.values())
    assert connectivity_at_least(original, 4)
    assert set(original) == set().union(*groups)
    for x, nbrs in original.items():
        for y in nbrs:
            shift = (bins[x] - bins[y]) % bin_count
            assert min(shift, bin_count - shift) <= reach

    colors = {u: 0}
    todo = [u]
    for x in todo:
        for y in original[x]:
            if y not in colors:
                colors[y] = 1 - colors[x]
                todo.append(y)
            assert colors[x] != colors[y]
    assert len(colors) == len(original)

    directed = set(arcs)
    for bank in groups:
        for backward in (False, True):
            reached = {next(iter(bank))}
            todo = list(reached)
            for x in todo:
                for y in original[x] & bank - reached:
                    arc = (y, x) if backward else (x, y)
                    if arc in directed:
                        reached.add(y)
                        todo.append(y)
            assert reached == bank
    sources = groups[0] | groups[1]
    membership = {v: i for i, region in enumerate(groups) for v in region}
    for x, y in directed:
        if membership[x] != membership[y]:
            assert x in sources and y in groups[2]
    for bank in groups[:2]:
        assert sum(len(original[x] - bank) for x in bank) == width

    div = {x: 0 for x in original}
    for x, y in directed:
        div[x] += 1
        div[y] -= 1
    assert div[u] == div[v] == 0
    assert all(abs(value) == 3 for x, value in div.items() if x not in roots)
    for bank in groups[:2]:
        assert sum(div[x] for x in bank) == width - 1

    reduced = set(directed)
    for before, center, after in splices:
        reduced.remove((before, center))
        reduced.remove((center, after))
        assert (before, after) not in reduced
        reduced.add((before, after))
    graph = undirected(list(reduced))
    assert set(graph) == set(original) - set(roots)
    assert all(len(nbrs) == 5 for nbrs in graph.values())
    assert connectivity_at_least(graph, 4)
    check_compatible_orientation(graph, colors)
    new_div = {x: 0 for x in graph}
    for x, y in reduced:
        new_div[x] += 1
        new_div[y] -= 1
    assert all(div[x] == value for x, value in new_div.items())
    return original


def rank_two(n):
    arcs, splices = [], []
    groups = [{(tag, i) for i in range(n)} for tag in ('A', 'B')]
    groups.append({(tag, i) for tag in ('E', 'O') for i in range(1, n)})
    for bank, tag in enumerate(('A', 'B')):
        add_cycle(arcs, [(tag, i) for i in range(n)])
        arcs.append(((tag, 3), (tag, 0)))
        for i in range(1, n):
            opposite = 'O' if (i + bank) % 2 == 0 else 'E'
            for offset in range(3):
                port = (opposite, 1 + (i + offset - 1) % (n - 1))
                if (i, offset) == (3, 2):
                    other = 'B' if tag == 'A' else 'A'
                    arcs.append(((other, 0), port))
                    splices.append(((other, 3), (other, 0), port))
                else:
                    arcs.append(((tag, i), port))
        splices.append(((tag, n - 1), (tag, 0), (tag, 1)))
    add_cycle(arcs, [(tag, i) for i in range(1, n) for tag in ('E', 'O')])
    bins = {v: v[1] for region in groups for v in region}
    graph = common_checks(arcs, groups, (('A', 0), ('B', 0)), splices, 3*n-2, bins, n, 5)
    for bank, tag in enumerate(('A', 'B')):
        used = set()
        for i in range(2 - bank, n - 1, 2):
            cycle = [(tag, i), (tag, i + 1), ('E', i + 1), ('O', i)]
            alt_sums = [0, 0]
            for j, (x, y) in enumerate(zip(cycle, cycle[1:] + cycle[:1])):
                edge = frozenset((x, y))
                assert y in graph[x] and edge not in used
                used.add(edge)
                for k in range(2):
                    if (x in groups[k]) != (y in groups[k]):
                        alt_sums[k] += (-1)**j
            assert abs(alt_sums[bank]) == 2 and alt_sums[1 - bank] == 0
        assert len(used) == 4 * (n//2 - 1)
    return arcs, (('A', 0), ('B', 0))


def rank_zero(n):
    arcs, splices, groups, bins = [], [], [set(), set(), set()], {}
    native_edges = [(i, j) for i in range(n) for j in range(5)]
    ordinary = [(i, j) for i, j in native_edges if (i, j) not in ((0, 0), (1, 0))]
    k = len(ordinary)
    for bank in (0, 1):
        root = (bank, 'root', 0)
        for i, j in native_edges:
            left, right = (bank, 'left', i), (bank, 'right', (i+j) % n)
            special = (i, j) in ((0, 0), (1, 0))
            mid = root if special else (bank, 'mid', 5*i+j)
            groups[bank].update((left, right, mid))
            bins[left], bins[right], bins[mid] = i, (i+j) % n, 0 if special else i
            before, after = (right, left) if j == 0 else (left, right)
            arcs.extend(((before, mid), (mid, after)))
            if special:
                splices.append((before, root, after))
        for idx, (i, j) in enumerate(ordinary):
            site = (bank, 'mid', 5*i+j)
            for shift in range(3):
                sink = (2, 'even' if bank == 0 else 'odd', (idx + shift) % k)
                arcs.append((site, sink))
                groups[2].add(sink)
            bins[2, 'even' if bank == 0 else 'odd', idx] = i
    add_cycle(arcs, [(2, parity, i) for i in range(k) for parity in ('even', 'odd')])
    roots = ((0, 'root', 0), (1, 'root', 0))
    graph = common_checks(arcs, groups, roots, splices, 3*k+1, bins, n, 4)
    for bank in groups[:2]:
        owners = [x for x in bank if graph[x] - bank]
        assert all(x[1] in ('root', 'mid') for x in owners)
    return arcs, roots


if __name__ == '__main__':
    for size in (10, 16, 42):
        rank_two(size)
    for size in (6, 9):
        rank_zero(size)
    print('Five actual punctured flows and four-edge-connected splits; '
          'ranks 0 and 2, root widths 28, 46, 85, 124, 130.')
