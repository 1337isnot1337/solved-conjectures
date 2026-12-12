"""Check prescribed currents and conditional marked sums on networks of branch sites."""

from collections import deque
from itertools import combinations, product
from random import Random

from verify_sparse_branch_exterior_cycles import completion
from verify_subcubic_socket_sums import partial_sums


def connect(graph, u, v):
    graph[u].add(v)
    graph[v].add(u)


def incidence_graph():
    pairs = list(combinations(range(6), 2))
    triples = [p for p in combinations(range(15), 3) if len(set().union(*(pairs[i] for i in p))) == 6]
    graph = [set() for _ in range(30)]
    assert len(triples) == 15
    for index, matching in enumerate(triples, 15):
        for point in matching:
            connect(graph, point, index)
    return graph


def girth(graph):
    shortest = len(graph) + 1
    for start in range(len(graph)):
        parent = {start: None}
        depth = {start: 0}
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if v not in parent:
                    parent[v] = u
                    depth[v] = depth[u] + 1
                    queue.append(v)
                elif parent[u] != v:
                    shortest = min(shortest, depth[u] + depth[v] + 1)
        assert len(depth) == len(graph)
    return shortest


def branch_network(base):
    graph = [row.copy() for row in base]
    for site in range(len(base)):
        offset = len(graph)
        gadget = [row.copy() for row in base]
        neighbor = min(gadget[0])
        gadget[0].remove(neighbor)
        gadget[neighbor].remove(0)
        gadget.append(set())
        fresh = len(gadget) - 1
        connect(gadget, fresh, 0)
        connect(gadget, fresh, neighbor)
        graph.extend({offset + u for u in row} for row in gadget)
        connect(graph, site, offset + fresh)
    return graph


def conditioned_cycle_sums(graph, length, pins, marked):
    # Cut the closing edge, condition both ends on its orientation and sum on the tree.
    free = [5 - len(row) - int(v in pins) for v, row in enumerate(graph)]
    result = set()
    for closing in (-1, 1):
        tree = [row.copy() for row in graph]
        tree[0].remove(length - 1)
        tree[length - 1].remove(0)
        parent = {0: None}
        order = [0]
        for u in order:
            for v in tree[u] - {parent[u]}:
                assert v not in parent
                parent[v] = u
                order.append(v)
        values = {}
        for u in reversed(order):
            children = sorted(tree[u] - {parent[u]})
            fixed = pins.get(u, 0) + closing * (int(u == 0) - int(u == length - 1))
            for entering in ((0,) if u == 0 else (-1, 1)):
                totals = set()
                for signs in product((-1, 1), repeat=len(children)):
                    demand = (-fixed + entering - sum(signs)) % 3
                    local = partial_sums(marked[u], free[u] - marked[u], demand)
                    for v, sign in zip(children, signs):
                        local = {(a + b) % 3 for a in local for b in values[v, sign]}
                    totals.update(local)
                values[u, entering] = totals
        result.update(values[0, 0])
    return result


def verify_conditional_words(rng):
    # All cycle sites are branches. Pins may be on a branch or an attached leaf.
    length = 15
    graph = [set() for _ in range(3 * length)]
    for u in range(length):
        connect(graph, u, (u + 1) % length)
        connect(graph, u, length + 2 * u)
        connect(graph, u, length + 2 * u + 1)
    checked = 0
    for owners in ((0, 5, 10), (0, 5, length + 20), (length, length + 10, length + 20)):
        for signs in product((-1, 1), repeat=len(owners)):
            pins = dict(zip(owners, signs))
            free = [5 - len(row) - int(u in pins) for u, row in enumerate(graph)]
            banks = [[0] * len(graph), free.copy()]
            for u in range(length):
                mark = [0] * len(graph)
                for site in (u, length + 2 * u, length + 2 * u + 1):
                    mark[site] = free[site]
                banks.append(mark)
            banks.extend([rng.randrange(s + 1) for s in free] for _ in range(12))
            for marked in banks:
                result = conditioned_cycle_sums(graph, length, pins, marked)
                if sum(marked) == 0:
                    assert result == {0}
                elif sum(marked) == sum(free):
                    assert result == {(-sum(signs)) % 3}
                else:
                    assert len(result) >= 2, (pins, marked, result)
                checked += 1
    return checked


if __name__ == '__main__':
    rng = Random(375)
    base = incidence_graph()
    assert girth(base) == 8 and all(len(row) == 3 for row in base)
    graph = branch_network(base)
    branches = {u for u, row in enumerate(graph) if len(row) == 4}
    assert branches == set(range(30)) and len(graph) == 32 * len(branches)
    assert all(graph[u] & branches == base[u] for u in branches)
    sockets = [(v, i) for v, row in enumerate(graph) for i in range(5 - len(row))]
    clustered = [(v, i) for v, i in sockets if v < 63]
    assert all(47 - 3 * f > 24 for f in range(7))
    for sample in range(80):
        pins = rng.sample(sockets if sample % 2 else clustered, 6)
        completion(graph, {leg: rng.choice((-1, 1)) for leg in pins})
    checked = verify_conditional_words(rng)
    print(f'80 six-pin completions on a {len(graph)}-site remainder with a cubic branch graph passed')
    print(f'{checked} conditional physical marked-sum profiles on an all-branch cycle passed')
