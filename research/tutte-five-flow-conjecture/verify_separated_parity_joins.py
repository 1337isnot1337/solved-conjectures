"""Check the physical counterexample and the partition certificate on K4."""

from collections import Counter, defaultdict
from itertools import combinations, product


def check_selection():
    edges = list(combinations(range(4), 2))
    pairs = list(combinations(range(6), 2))
    partitions = []
    for labels in product(range(4), repeat=4):
        if list(dict.fromkeys(labels)) != list(range(max(labels) + 1)):
            continue
        if max(labels):
            crossing = [i for i, (a, b) in enumerate(edges) if labels[a] != labels[b]]
            partitions.append((max(labels) + 1, crossing))
    trees = []
    for choice in combinations(range(6), 3):
        if all(any(i in choice for i in crossing) for _, crossing in partitions):
            trees.append(sum(1 << pairs.index(pair) for pair in combinations(choice, 2)))
    assert len(trees) == 16
    failing = 0
    for conflicts in range(1 << len(pairs)):
        if any(conflicts & tree == 0 for tree in trees):
            continue
        failing += 1
        neighbors = [0] * 6
        for j, (a, b) in enumerate(pairs):
            if conflicts >> j & 1:
                neighbors[a] |= 1 << b
                neighbors[b] |= 1 << a
        for t, crossing in partitions:
            required = sum(1 << i for i in crossing)
            limit = min(2 * (t - 2), len(crossing))
            for selected in combinations(crossing, limit):
                cover = 0
                for i in selected:
                    cover |= neighbors[i]
                if cover & required == required:
                    break
            else:
                continue
            break
        else:
            raise AssertionError('no open-neighborhood obstruction')
    assert failing == 7245
    return failing


def build_example(d):
    assert d >= 5 and d % 2 == 1 and d % 3
    currents = []
    sockets = defaultdict(dict)
    next_vertex = 0

    def ring(values):
        nonlocal next_vertex
        sites = list(range(next_vertex, next_vertex + len(values)))
        currents.extend((a, b, value) for a, b, value in
                        zip(sites, sites[1:] + sites[:1], values))
        next_vertex += len(values)
        return sites

    for host in range(d + 1):
        adjacent = [i for i in range(d + 1) if i != host]
        for i, site in enumerate(ring([2, 1, 3] * d)):
            sockets[host, adjacent[i % d]][i % 3] = site
    for a, b in combinations(range(d + 1), 2):
        sites = iter(ring([2, 3, 1] * 2))
        for u, v in ((a, b), (b, a)):
            for j, value in enumerate((1, 1, -2)):
                currents.append((sockets[u, v][j], next(sites), value))

    divergences = [0] * next_vertex
    degree = Counter()
    undirected = set()
    for a, b, x in currents:
        assert 0 < abs(x) < 4 and a != b
        divergences[a] += x
        divergences[b] -= x
        degree.update((a, b))
        undirected.add(tuple(sorted((a, b))))
    assert not any(divergences) and set(degree.values()) == {3}
    assert len(undirected) == len(currents)
    return sorted(undirected)


def check_small_cuts(edges):
    # Fundamental cycle incidences identify all binary cuts. Split a 4- or
    # 5-edge candidate after its first two indices for a meet-in-the-middle scan.
    order = max(max(edge) for edge in edges) + 1
    neighbors = [[] for _ in range(order)]
    for i, (a, b) in enumerate(edges):
        neighbors[a].append((b, i))
        neighbors[b].append((a, i))
    parent = {0: (0, -1)}
    traversal = [0]
    for a in traversal:
        for b, edge in neighbors[a]:
            if b not in parent:
                parent[b] = (a, edge)
                traversal.append(b)
    assert len(parent) == order
    tree = {edge for _, edge in parent.values()}
    syndrome = [0] * len(edges)
    vertex_parity = [0] * order
    for j, (a, b) in enumerate(edges):
        if j not in tree:
            syndrome[j] = 1 << j
            vertex_parity[a] ^= syndrome[j]
            vertex_parity[b] ^= syndrome[j]
    for b in reversed(traversal[1:]):
        a, edge = parent[b]
        syndrome[edge] = vertex_parity[b]
        vertex_parity[a] ^= vertex_parity[b]
    assert not vertex_parity[0]

    widths = Counter()

    def confirm(cut):
        removed = set(cut)
        reachable = {0}
        queue = [0]
        for a in queue:
            for b, edge in neighbors[a]:
                if edge not in removed and b not in reachable:
                    reachable.add(b)
                    queue.append(b)
        # Every observed cut has a tree on one side by the cubic degree identity.
        assert min(len(queue), order - len(queue)) == len(cut) - 2
        widths[len(cut)] += 1

    ids = range(len(edges))
    assert all(syndrome)
    by_pair = defaultdict(list)
    for i, j in combinations(ids, 2):
        key = syndrome[i] ^ syndrome[j]
        assert key
        for a, b in by_pair.get(key, ()):
            if b < i:
                confirm((a, b, i, j))
        by_pair[key].append((i, j))
    for i, j, k in combinations(ids, 3):
        key = syndrome[i] ^ syndrome[j] ^ syndrome[k]
        if not key:
            confirm((i, j, k))
        for a, b in by_pair.get(key, ()):
            if b < i:
                confirm((a, b, i, j, k))
    assert widths == {3: 180, 4: 270, 5: 540}
    return dict(sorted(widths.items()))


if __name__ == '__main__':
    print('K4 conflict graphs:', 2**15, 'without a stable tree:', check_selection())
    for d in (5, 7, 11):
        physical = build_example(d)
        print('d =', d, 'integer four-flow edges:', len(physical))
        if d == 5:
            print('all nonempty physical cuts of width at most 5:', check_small_cuts(physical))
