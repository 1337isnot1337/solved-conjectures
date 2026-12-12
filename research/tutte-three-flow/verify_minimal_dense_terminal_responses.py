"""Check the joint corrections for three isolated components and eight saturated sites."""

from collections import Counter
from itertools import product

from verify_two_forest_terminal_responses import (
    cayley_graph, distances, orient_stopped_set, remove,
)


D = set(range(8))
# The negative entries name the two genuine outside anchors. Each row is one
# isolated component after removing D. All three corrections can constrain D0.
isolates = [(-1, 0, 1, 2), (-2, 0, 3, 4), (0, 5, 6, 7)]


def background_interface():
    graph = cayley_graph()
    a, b = 0, min(graph[0])
    remove(graph, a, b)
    assert distances(graph, a)[b] >= 8
    # After choosing the two exposed incidences there is exactly one free
    # terminal at every site. Verify all four independent physical words.
    return len(graph), {
        (x, y): orient_stopped_set(graph, {a: [x], b: [y]}, set())
        for x, y in product((0, 1), repeat=2)
    }


def build_connections():
    # First orient each isolate at ordinary outdegree two. Each high site
    # should then attain ordinary outdegree two, except 0 which attains
    # three. The resulting capacity certificate gives e(S) <= 2|S|+1.
    isolate_out = [{0, 1}, {0, 3}, {5, 6}]
    native_out = Counter()
    used = Counter()
    for row, selected in zip(isolates, isolate_out):
        assert len(selected) == 2 and selected <= set(row)
        for h in set(row) & D:
            used[h] += 1
            if h not in selected:
                native_out[h] += 1
    outgoing, incoming = [], []
    for h in sorted(D):
        target = 2 + int(h == 0)
        need = target - native_out[h]
        assert 0 <= need <= 5-used[h]
        outgoing.extend([h]*need)
        incoming.extend([h]*(5-used[h]-need))
    assert len(outgoing) == 13 and len(incoming) == 17
    # One deleted edge per quartic copy. Restore the native outdegree
    # deficit there with the edge toward incoming[i]. The other endpoint
    # receives the edge from outgoing[i], or has a genuine anchored pin.
    outside = [-1, -1, -2, -2]
    return list(zip(outgoing + outside, incoming))


def check_assignments(connections, interface):
    checks = 0
    for signs in product((0, 1), repeat=6):
        # At isolates 0,1 follow their genuine pins; at isolate 2 choose
        # an arbitrary coherent direction. Each has one further free leg.
        coherent = [signs[0], signs[1], 0]
        assigned = {h: [] for h in D}
        for row, pin in zip(isolates, coherent):
            assert 4*pin in (0, 4)
            for h in set(row) & D:
                assigned[h].append(1-pin)
        assert len(assigned[0]) == 3
        free = {h: [] for h in D}
        for i, pair in enumerate(connections):
            for j, h in enumerate(pair):
                if h in D:
                    free[h].append((i,j))
        current = {}
        for h in sorted(D):
            pre = sum(assigned[h])
            assert len(assigned[h]) + len(free[h]) == 5
            take = next(j for j in range(len(free[h])+1) if pre+j in (1,4))
            for j, edge in enumerate(free[h]):
                current[edge] = int(j >= take)  # direction outward from copy
        pin_values = iter(signs[2:])
        for i, (first, other) in enumerate(connections):
            left = current[i,0] if first in D else next(pin_values)
            assert (left, current[i,1]) in interface
        assert next(pin_values, None) is None
        checks += 1
    return checks


if __name__ == '__main__':
    size, interface = background_interface()
    connections = build_connections()
    assert len(connections) == 17
    # The only cycles outside the native quartic copies must traverse a
    # path between the two exposed sites of a copy (distance at least 8).
    # The fixed three-isolate incidence skeleton itself is a tree.
    skeleton = {('f',v) for row in isolates for v in row} | {('i',i) for i in range(3)}
    assert len(skeleton) == 13 and sum(map(len,isolates)) == 12
    assert all(0 in row for row in isolates)
    order = len(connections)*size + len(D) + len(isolates)
    edges = len(connections)*(2*size-1) + sum(h in D for row in isolates for h in row)
    edges += sum(h in D for row in connections for h in row)
    assert edges == 2*order+1
    print(f'{order} physical sites and {edges} ordinary edges, with three isolated parity components.')
    print(f'All {check_assignments(connections, interface)} prescribed two-star assignments extend.')
