"""Check direct responses and arbitrarily repeatable layers in the owner-core reduction."""

from itertools import product

from verify_cubic_branch_networks import girth
from verify_owner_cut_parity_absorption import components


def pinned_star_variations():
    tested = 0
    for leg, spoke in product((1, 2), (0, 1)):
        for labels in product((0, 1), repeat=3):
            if len(set(labels)) != 2:
                continue
            sums = set()
            for native in product((0, 1), repeat=3):
                if (4 - 2 * (spoke + sum(native))) % 3 == leg:
                    sums.add(sum(mark * (2 * bit - 1) for mark, bit in zip(labels, native)) % 3)
            assert len(sums) >= 2
            tested += 1
    return tested


def component_depth(graph, initial):
    pending = [(initial, 0)]
    depths = []
    while pending:
        sites, depth = pending.pop()
        degree = {u: len(graph[u] & sites) for u in sites}
        if max(degree.values()) <= 3 or sum(degree.values()) <= 2 * len(sites):
            depths.append(depth)
            continue
        core = {u for u in sites if degree[u] == 4}
        while True:
            supported = {u for u in core if len(graph[u] & core) >= 3}
            if supported == core:
                break
            core = supported
        if not core:
            return None
        rest = sites - core
        if not rest:
            depths.append(depth + 1)
        pending.extend((group, depth + 1) for group in components(graph, rest))
    assert len(set(depths)) == 1
    return depths[0]


def layered_base(layer_count):
    shifts = (17, -9, 37, -37, 9, -17)
    native = [{(v - 1) % 90, (v + 1) % 90, (v + shifts[v % 6]) % 90} for v in range(90)]
    assert girth(native) == 10
    graph = []
    for j in range(layer_count):
        for u in range(90):
            row = {90 * j + v for v in native[u]}
            if j:
                row.add(90 * (j - 1) + u)
            if j + 1 < layer_count:
                row.add(90 * (j + 1) + u)
            graph.append(row)
    return graph


def check_cover_balls(graph):
    # Base 16 and 4-bit slots separate the nonzero integer coefficient
    # vectors of every closed walk of length <=8. Translations in the fiber
    # reduce the radius-four check to one root per base vertex.
    modulus = 1 << (4 * (len(graph) - 90))
    neighbors = []
    for u, row in enumerate(graph):
        arcs = []
        for v in row:
            voltage = 0
            if abs(u - v) == 90:
                voltage = 1 << (4 * min(u, v))
                if v < u:
                    voltage = -voltage
            arcs.append((v, voltage))
        neighbors.append(arcs)
    for root in range(len(graph)):
        visited = {(root, 0)}
        front = [(root, 0, -1)]
        for _ in range(4):
            following = []
            for u, fiber, parent in front:
                for v, voltage in neighbors[u]:
                    if v == parent:
                        continue
                    edge_fiber = (fiber + voltage) % modulus
                    state = (v, edge_fiber)
                    assert state not in visited
                    visited.add(state)
                    following.append((v, edge_fiber, u))
            front = following
    return len(graph)


def density_max():
    maximum = 0
    for weak in range(12):
        for shell_deficit in range(7):
            for base_deficit in range(7 - shell_deficit):
                for strong_shell in range(shell_deficit + 1):
                    for strong_base in range((weak + base_deficit) // 2 + 1):
                        maximum = max(maximum, weak + strong_shell + strong_base)
    assert maximum == 22
    return maximum


if __name__ == '__main__':
    print(f'All {pinned_star_variations()} nonconstant marking and fixed spoke/leg combinations vary.')
    for depth in range(1, 13):
        base = layered_base(2 * depth + 1)
        assert component_depth(base, set(range(len(base)))) == depth
    verified = check_cover_balls(layered_base(11))
    print(f'The recursion takes depths 1 through 12; {verified} root types certify girth at least nine in the finite 11-layer cover.')
    print(f'The maximum integer order consistent with the density inequalities is {density_max()}.')
