"""Check the two simple quintic families by integral flow on their physical edges."""

from itertools import combinations, product

from verify_original_circular_puncture import Network


class Instance:
    def __init__(self):
        self.positive = []
        self.edges = []
        self.pairs = []

    def vertices(self, positive):
        first = len(self.positive)
        self.positive.extend(positive)
        return list(range(first, len(self.positive)))

    def part(self, large, top):
        degrees = [True] * (4 if large else 3) + [False] * (2 if large else 1)
        vertices = self.vertices([s == top for s in degrees])
        deleted = {(0, 1), (2, 3), (4, 5)} if large else set()
        self.edges.extend((vertices[i], vertices[j]) for i, j in combinations(range(len(vertices)), 2)
                          if (i, j) not in deleted)
        return vertices

    def octahedral_module(self):
        top = self.part(True, True)
        bottom = self.part(True, False)
        self.edges.extend(zip(top[:4], bottom[:4]))
        return top, bottom


def cycle_family(count):
    graph = Instance()
    top, bottom = graph.octahedral_module()
    ports = [(top[-2:], bottom[-2:])]
    for _ in range(count):
        top = graph.part(False, True)
        bottom = graph.part(False, False)
        graph.pairs.append((top[0], bottom[0]))
        for j in range(3):
            graph.edges.extend(((top[j], bottom[j]), (top[j], bottom[(j+1) % 3])))
        ports.append(([top[-1]] * 2, [bottom[-1]] * 2))
    for i in range(len(ports)):
        for side in range(2):
            graph.edges.append((ports[i][side][1], ports[(i+1) % len(ports)][side][0]))
    return graph


def selector(graph, p, top):
    plus = graph.vertices([top] * p)
    minus = graph.vertices([not top] * (2*p-1))
    blocks = [minus[i:i+2] for i in range(0, len(minus), 2)]
    shifted = [minus[:1]] + [minus[i:i+2] for i in range(1, len(minus), 2)]
    for shift, partition in ((0, blocks), (2, shifted)):
        cycle = []
        for j, block in enumerate(partition):
            cycle.extend([plus[(j+shift) % p], *block])
        graph.edges.extend(zip(cycle, cycle[1:] + cycle[:1]))
    return plus + minus


def hub_family(p):
    graph = Instance()
    hubs = [selector(graph, p, top) for top in (True, True, False, False)]
    for i in range(3*p - 1):
        top, bottom = graph.octahedral_module()
        graph.pairs.append((top[0], bottom[0]))
        graph.edges.extend((port, hub[i]) for port, hub in zip(top[-2:] + bottom[-2:], hubs))
    return graph


def deficiency(graph, demote=None, promote=None):
    # A reversal transfers one unit of outdegree from the tail to the head.
    n = len(graph.positive)
    residual = Network(n + 2)
    excess = [-4 if sign else -1 for sign in graph.positive]
    if demote is not None:
        excess[demote] += 3
        excess[promote] -= 3
    for a, b in graph.edges:
        residual.arc(a, b, 1)
        excess[a] += 1
    for v, value in enumerate(excess):
        if value > 0:
            residual.arc(n, v, value)
        if value < 0:
            residual.arc(v, n+1, -value)
    assert sum(excess) == 0
    return sum(max(x, 0) for x in excess) - residual.maximum(n, n+1)


def check(graph, baseline):
    n = len(graph.positive)
    edges = {tuple(sorted(edge)) for edge in graph.edges}
    assert len(edges) == len(graph.edges) and all(a != b for a, b in edges)
    assert all(sum(v in edge for edge in edges) == 5 for v in range(n))
    assert sum(graph.positive) * 2 == n
    for target in range(1, n):
        network = Network(n)
        for a, b in edges:
            network.arc(a, b, 1)
            network.arc(b, a, 1)
        assert network.maximum(0, target) >= 4
    assert deficiency(graph) == baseline
    for (i, (u, _)), (j, (_, v)) in product(enumerate(graph.pairs), repeat=2):
        assert (deficiency(graph, u, v) == 0) == (i == j)
    print(f'{n} vertices, deficiency {baseline}, identity swap matrix of order {len(graph.pairs)}')


if __name__ == '__main__':
    check(cycle_family(2), 1)
    check(cycle_family(6), 1)
    check(hub_family(5), 2)
