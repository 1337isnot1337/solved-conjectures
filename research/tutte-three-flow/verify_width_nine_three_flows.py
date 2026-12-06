"""Replay the finite local claims in the width-nine three-flow theorem."""

from itertools import combinations, permutations, product


def response(order, edges):
    demands = set()
    for currents in product((-1, 1), repeat=len(edges)):
        divergences = [0] * order
        for (left, right), current in zip(edges, currents):
            divergences[left] += current
            divergences[right] -= current
        demands.add(tuple(value % 3 for value in divergences))
    return demands


def check_wheel_responses():
    for order in (4, 5):
        rim = order - 1
        edges = [(rim, v) for v in range(rim)]
        edges += [(v, (v + 1) % rim) for v in range(rim)]
        expected = {v for v in product(range(3), repeat=order) if sum(v) % 3 == 0}
        if order == 4:
            expected.remove((0,) * order)
        assert response(order, edges) == expected
        print(f'Wheel on {order} vertices: {len(expected)} boundary demands')


def check_simple_banks(order):
    vertices = range(order)
    edges = list(combinations(vertices, 2))
    bit = {edge: 1 << i for i, edge in enumerate(edges)}
    patterns = {sum(bit[e] for e in combinations(clique, 2))
                for clique in combinations(vertices, 4)}
    for center in vertices:
        neighbors = [v for v in vertices if v != center]
        for rim in permutations(neighbors, 4):
            spokes = [tuple(sorted((center, v))) for v in rim]
            cycle = [tuple(sorted((v, rim[(i + 1) % 4]))) for i, v in enumerate(rim)]
            patterns.add(sum(bit[e] for e in spokes + cycle))
    count = 0
    for graph in range(1 << len(edges)):
        if 5 * order - 2 * graph.bit_count() <= 9:
            assert any(graph & pattern == pattern for pattern in patterns)
            count += 1
    print(f'Simple {order}-vertex banks: {count}')


def check_four_site_carving():
    vertices = range(4)
    pairs = list(combinations(vertices, 2))
    count = 0
    for multiplicities in product(range(6), repeat=len(pairs)):
        if 20 - 2 * sum(multiplicities) > 9:
            continue
        degrees = [sum(m for edge, m in zip(pairs, multiplicities) if v in edge)
                   for v in vertices]
        if max(degrees) > 5:
            continue
        edge_count = dict(zip(pairs, multiplicities))
        cherries = [e for e in pairs if edge_count[e]]
        disjoint = any(set(e).isdisjoint(f) for e, f in combinations(cherries, 2))
        triple = any(sum(edge_count[e] for e in combinations(shore, 2)) >= 3
                     for shore in combinations(vertices, 3))
        assert disjoint or triple
        count += 1
    print(f'Multigraph four-site carving tests: {count}')


if __name__ == '__main__':
    check_wheel_responses()
    for size in (4, 5, 6):
        check_simple_banks(size)
    check_four_site_carving()
