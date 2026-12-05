"""Verify ternary completions on a tight two-forest graph in both parity cases."""

from collections import deque
from itertools import product


def canonical(matrix):
    return min(matrix, tuple(-entry % 11 for entry in matrix))


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return canonical(tuple(x % 11 for x in (a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h)))


def cayley_graph():
    generators = [(1, 0, 10, 1), (3, 7, 1, 10)]
    generators += [canonical((d, -b % 11, -c % 11, a)) for a, b, c, d in generators]
    identity = (1, 0, 0, 1)
    group = [identity]
    indices = {identity: 0}
    graph = []
    for matrix in group:
        row = set()
        for generator in generators:
            neighbor = multiply(matrix, generator)
            if neighbor not in indices:
                indices[neighbor] = len(group)
                group.append(neighbor)
            row.add(indices[neighbor])
        graph.append(row)
    assert len(graph) == 660 and all(len(row) == 4 for row in graph)
    depths = distances(graph, 0)
    # A full radius-four tree at the identity rules out cycles of length
    # at most eight at every vertex, by translation.
    assert [sum(d == k for d in depths.values()) for k in range(5)] == [1, 4, 12, 36, 108]
    for neighbor in graph[0]:
        assert local_edge_connectivity(graph, neighbor) == 4
    return graph


def distances(graph, root):
    result = {root: 0}
    order = [root]
    for u in order:
        for v in graph[u] - result.keys():
            result[v] = result[u] + 1
            order.append(v)
    return result


def local_edge_connectivity(graph, target):
    residual = [{v: 1 for v in row} for row in graph]
    answer = 0
    while True:
        parent = {0: None}
        queue = deque([0])
        while queue and target not in parent:
            u = queue.popleft()
            for v, capacity in residual[u].items():
                if capacity and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if target not in parent:
            return answer
        v = target
        while v:
            u = parent[v]
            residual[u][v] -= 1
            residual[v][u] += 1
            v = u
        answer += 1


def remove(graph, u, v):
    graph[u].remove(v)
    graph[v].remove(u)


def join(graph, u, v):
    graph[u].add(v)
    graph[v].add(u)


def tight_example(graph):
    # Every proper set of the quartic Cayley graph has boundary >=4:
    # translate one end of a cut edge to the identity and use the four
    # edge-disjoint paths computed above. Deleting two edges therefore
    # makes the full set tight and leaves every proper two-forest bound.
    native = [set(row) for row in graph]
    a, b = 0, min(graph[0])
    remove(native, a, b)
    far = distances(native, a)
    pairs = [(c, d) for c in range(len(native)) for d in native[c]
             if c < d and min(far[c], far[d]) >= 7]
    for c, d in pairs:
        remove(native, c, d)
        if c not in distances(native, a):
            raise AssertionError('Disconnecting pair in a four-edge-connected graph')
        # Test the outside stars against the actual augmented graph.
        augmented = [set(row) for row in native] + [set(), set()]
        pivot, anchor = len(native), len(native) + 1
        for u, v in [(pivot, a), (pivot, b), (anchor, a), (anchor, c), (anchor, d)]:
            if distances(augmented, u).get(v, 9) < 8:
                break
            join(augmented, u, v)
        else:
            return native, (a, b, c, d)
        join(native, c, d)
    raise AssertionError('No suitable separated pair')


def orient_stopped_set(graph, pins, expected_saturated):
    fixed = [list(pins.get(u, ())) for u in range(len(graph))]
    saturated = {u for u, row in enumerate(graph) if len(row) + len(fixed[u]) == 5}
    assert saturated == expected_saturated
    assert all(len(row) + len(fixed[u]) in (4, 5) for u, row in enumerate(graph))
    tails = {}

    def orient(u, v, out):
        edge = (min(u, v), max(u, v))
        assert edge not in tails
        tails[edge] = u if out else v
        fixed[u].append(out)
        fixed[v].append(1-out)

    for u in sorted(saturated):
        for v in sorted(graph[u] & saturated):
            if u < v:
                orient(u, v, 1)
    for u in sorted(saturated):
        free = sorted(graph[u] - saturated)
        need = next(i for i in range(len(free) + 1) if sum(fixed[u]) + i in (1, 4))
        for i, v in enumerate(free):
            orient(u, v, int(i < need))
    unseen = set(range(len(graph))) - saturated
    exceptions = 0
    while unseen:
        first = min(unseen)
        component = {first}
        order = [first]
        for u in order:
            for v in (graph[u] & unseen) - component:
                component.add(v)
                order.append(v)
        unseen -= component
        internal_edges = sum(len(graph[u] & component) for u in component) // 2
        parity_mismatch = (internal_edges + sum(sum(fixed[u]) for u in component) - len(component)) % 2
        if parity_mismatch:
            # Locate the absorptive site by the two conditions proved in
            # the end-block argument, without relying on a block library.
            for root in sorted(component):
                if len(fixed[root]) > 1:
                    continue
                remaining = component - {root}
                visited = {min(remaining)}
                order = list(visited)
                for u in order:
                    for v in (graph[u] & remaining) - visited:
                        visited.add(v)
                        order.append(v)
                if remaining == visited:
                    break
            else:
                raise AssertionError('No parity-correction site')
            direction = fixed[root][0] if fixed[root] else 0
            for v in sorted(graph[root] & component):
                orient(root, v, direction)
            component.remove(root)
            exceptions += 1
        root = min(component)
        parent = {root: None}
        order = [root]
        for u in order:
            for v in sorted((graph[u] & component) - parent.keys()):
                parent[v] = u
                order.append(v)
        assert set(order) == component
        for u in order:
            for v in graph[u] & component:
                if u < v and parent[u] != v and parent[v] != u:
                    orient(u, v, 1)
        for u in reversed(order[1:]):
            orient(u, parent[u], 1 - sum(fixed[u]) % 2)
        assert all(sum(fixed[u]) % 2 for u in component)
    assert len(tails) == sum(map(len, graph)) // 2
    # Recalculate the actual outward degree from the original pin data
    # and orientation. Install the final free terminal wherever present.
    for u, row in enumerate(graph):
        outward = sum(pins.get(u, ())) + sum(tails[min(u, v), max(u, v)] == u for v in row)
        if u not in saturated:
            assert len(row) + len(pins.get(u, ())) == 4
            outward += next(b for b in (0, 1) if outward + b in (1, 4))
        assert outward in (1, 4)
    return exceptions


def exhaust(graph, owners, saturated):
    corrections = 0
    for signs in product((0, 1), repeat=len(owners)):
        pins = {}
        for u, sign in zip(owners, signs):
            pins.setdefault(u, []).append(sign)
        corrections += orient_stopped_set(graph, pins, saturated)
    assert corrections
    return 2**len(owners), corrections


if __name__ == '__main__':
    native, (a, b, c, d) = tight_example(cayley_graph())
    endpoints = {a, b, c, d}
    u, v = next((u, v) for u, row in enumerate(native) for v in row
                if u < v and not ({u, v} & endpoints))
    six = exhaust(native, [a, b, c, d, u, v], {u, v})
    overlapping = exhaust(native, [a, b, a, c, d], {a})
    print(f'{len(native)}-site tight graph, six prescriptions: {six[0]} assignments, {six[1]} parity corrections.')
    print(f'Overlapping anchored prescriptions: {overlapping[0]} assignments, {overlapping[1]} parity corrections.')
