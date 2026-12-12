#!/usr/bin/env python3
"""Exhaust the at-most-one-zero flow reconfiguration graph of the 12-vertex control.

All arithmetic and all searches are exact. This checks one finite graph;
it does not assert the universal plateau-exchange statement.
"""

from collections import Counter, deque
from itertools import product

from residual_repair import EDGES, FLOW


def forest_coordinates(n, edges):
    adjacency = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        adjacency[u].append((v, e))
        adjacency[v].append((u, e))
    parent = {0: (None, None)}
    order = [0]
    tree = set()
    for u in order:
        for v, e in adjacency[u]:
            if v not in parent:
                parent[v] = (u, e)
                tree.add(e)
                order.append(v)
    assert len(order) == n
    chords = tuple(e for e in range(len(edges)) if e not in tree)
    return parent, order, chords


def flows(n, edges, modulus=5):
    parent, order, chords = forest_coordinates(n, edges)
    for values in product(range(modulus), repeat=len(chords)):
        d = [0] * n
        flow = [0] * len(edges)
        for e, x in zip(chords, values):
            u, v = edges[e]
            flow[e] = x
            d[u] += x
            d[v] -= x
        for v in reversed(order[1:]):
            u, e = parent[v]
            flow[e] = (d[v] if edges[e] == (u, v) else -d[v]) % modulus
            d[u] += d[v]
        assert d[0] % modulus == 0
        yield tuple(flow)


def binary_cycle_support(flow):
    """Independent cycle census from all 2**7 binary cycle-space elements."""
    support = frozenset(e for e, x in enumerate(flow) if x)
    if not support:
        return None
    adjacency = {}
    for e in support:
        u, v = EDGES[e]
        adjacency.setdefault(u, []).append(v)
        adjacency.setdefault(v, []).append(u)
    if any(len(vs) != 2 for vs in adjacency.values()):
        return None
    root = min(adjacency)
    seen, queue = {root}, [root]
    for u in queue:
        for v in adjacency[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return support if len(seen) == len(adjacency) else None


def transport_sets(flow, amount):
    """Forward reachable set R and backward reachable set T across its zero."""
    zero = flow.index(0)
    u, v = EDGES[zero]
    forward = [[] for _ in range(12)]
    backward = [[] for _ in range(12)]
    for e, (a, b) in enumerate(EDGES):
        if e == zero:
            continue
        for x, y, sign in ((a, b, 1), (b, a, -1)):
            if (flow[e] + sign * amount) % 5:
                forward[x].append(y)
                backward[y].append(x)
    def reach(root, adjacency):
        seen, queue = {root}, [root]
        for x in queue:
            for y in adjacency[x]:
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        return seen
    return zero, reach(u, forward), reach(v, backward)


def cycles(n, edges):
    """Each simple cycle once, with its signed edge-incidence vector."""
    adjacency = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        adjacency[u].append((v, e, 1))
        adjacency[v].append((u, e, -1))
    for start in range(n):
        def walk(path, used, steps):
            u = path[-1]
            for v, e, sign in adjacency[u]:
                if v == start and len(path) >= 3:
                    if path[1] < path[-1]:
                        yield tuple(steps + [(e, sign)])
                elif v > start and v not in used:
                    yield from walk(path + [v], used | {v}, steps + [(e, sign)])
        yield from walk([start], {start}, [])


def neighbors(flow, cycle_list):
    for cycle in cycle_list:
        for amount in range(1, 5):
            candidate = list(flow)
            for e, sign in cycle:
                candidate[e] = (candidate[e] + amount * sign) % 5
            if candidate.count(0) <= 1:
                yield tuple(candidate), cycle, amount


def main():
    histogram = Counter()
    allowed = set()
    for flow in flows(12, EDGES):
        zeros = flow.count(0)
        histogram[zeros] += 1
        if zeros <= 1:
            allowed.add(flow)
    assert sum(histogram.values()) == 5**7
    cycle_list = list(cycles(12, EDGES))
    dfs_supports = {frozenset(e for e, _ in c) for c in cycle_list}
    binary_supports = {binary_cycle_support(f) for f in flows(12, EDGES, 2)} - {None}
    assert dfs_supports == binary_supports
    assert len(dfs_supports) == len(cycle_list) == 91
    assert histogram[0] == 576 and histogram[1] == 4848
    for flow in allowed:
        d = [0] * 12
        for (u, v), x in zip(EDGES, flow):
            d[u] += x
            d[v] -= x
        assert all(x % 5 == 0 for x in d)
    print('Zero-count histogram:', dict(sorted(histogram.items())), flush=True)
    print('Simple cycles:', len(cycle_list), 'allowed states:', len(allowed), flush=True)

    # Multi-source BFS measures distance to the nowhere-zero states. If it
    # misses any allowed state, that state lies in a component without one.
    distance = {flow: 0 for flow in allowed if 0 not in flow}
    predecessor = {}
    queue = deque(distance)
    directed_edges = 0
    while queue:
        flow = queue.popleft()
        for other, cycle, amount in neighbors(flow, cycle_list):
            assert other in allowed
            directed_edges += 1
            if other not in distance:
                distance[other] = distance[flow] + 1
                predecessor[other] = (flow, cycle, (-amount) % 5)
                queue.append(other)
    missed = allowed - distance.keys()
    print('States unreachable from every nowhere-zero flow:', len(missed), flush=True)
    print('Distance histogram:', dict(sorted(Counter(distance.values()).items())), flush=True)
    if missed:
        print('Counterexample state:', min(missed), flush=True)
        raise AssertionError('The universal plateau assertion fails on this control.')
    assert Counter(distance.values()) == {0: 576, 1: 4840, 2: 8}
    for flow, depth in distance.items():
        if depth != 2:
            continue
        for amount in range(1, 5):
            zero, r, t = transport_sets(flow, amount)
            assert r.isdisjoint(t) and r | t == set(range(12))
            crossing = [e for e, (u, v) in enumerate(EDGES)
                        if e != zero and ((u in r and v in t) or (u in t and v in r))]
            assert len(crossing) == 5
    print('All eight traps have R union T = V and five transport edges for every increment.', flush=True)

    # Exhaust connected components as well: distance-to-target alone does not
    # assert that all nowhere-zero flows belong to a single component.
    unseen = set(allowed)
    component_types = Counter()
    while unseen:
        root = unseen.pop()
        queue = deque([root])
        size = 0
        full = 0
        while queue:
            flow = queue.popleft()
            size += 1
            full += 0 not in flow
            for other, _, _ in neighbors(flow, cycle_list):
                if other in unseen:
                    unseen.remove(other)
                    queue.append(other)
        component_types[size, full] += 1
    print('Components (states, nowhere-zero states):', dict(component_types), flush=True)
    print('Directed reconfiguration edges:', directed_edges, flush=True)
    assert component_types == {(5424, 576): 1}
    assert directed_edges == 350312
    state = tuple(FLOW)
    print('Original strict-augmentation trap distance:', distance[state], flush=True)
    print('Start:', state, flush=True)
    while distance[state]:
        other, cycle, amount = predecessor[state]
        check = list(state)
        for e, sign in cycle:
            check[e] = (check[e] + amount * sign) % 5
        assert tuple(check) == other
        print('Add', amount, 'on cycle', cycle, 'giving', other, flush=True)
        state = other


if __name__ == '__main__':
    main()
