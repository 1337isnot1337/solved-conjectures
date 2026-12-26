"""Check the quintic trail state sum and its connected representation."""

from itertools import combinations, product


def trail_state(edges, incidences, pairs):
    # Joining edge ends at each continued pair groups edges into whole trails.
    parent = list(range(len(edges)))

    def root(edge):
        while parent[edge] != edge:
            edge = parent[edge]
        return edge

    for first, second in pairs:
        parent[root(first)] = root(second)

    endpoints = {}
    for vertex, star in enumerate(incidences):
        for edge in star:
            if edge not in pairs[vertex]:
                endpoints.setdefault(root(edge), []).append(vertex)
    closed = len({root(edge) for edge in range(len(edges))}) - len(endpoints)
    neighbors = [[] for _ in incidences]
    for first, second in endpoints.values():
        neighbors[first].append(second)
        neighbors[second].append(first)

    color = {}
    components = 0
    for start in range(len(neighbors)):
        if start in color:
            continue
        color[start] = 0
        components += 1
        stack = [start]
        while stack:
            vertex = stack.pop()
            for target in neighbors[vertex]:
                if target in color:
                    if color[target] == color[vertex]:
                        return None
                else:
                    color[target] = 1 - color[vertex]
                    stack.append(target)
    return components, closed


def check(name, order, edges, full_sum=True):
    incidences = [[i for i, edge in enumerate(edges) if v in edge]
                  for v in range(order)]
    assert all(len(star) == 5 for star in incidences)
    local_pairs = [list(combinations(star, 2)) for star in incidences]
    flows = 0
    for word in range(1 << len(edges)):
        tails = [edge[(word >> i) & 1] for i, edge in enumerate(edges)]
        if any(sum(tails[i] == v for i in star) not in (1, 4)
               for v, star in enumerate(incidences)):
            continue
        flows += 1
        allowed = [[(i, j) for i, j in pairs if (tails[i] == v) != (tails[j] == v)]
                   for v, pairs in enumerate(local_pairs)]
        assert all(len(pairs) == 4 for pairs in allowed)
        assert any(trail_state(edges, incidences, pairs) == (1, 0)
                   for pairs in product(*allowed))

    print(f"{name}: {flows} flows, each with a connected full-edge routing")
    if full_sum:
        total = 0
        for pairs in product(*local_pairs):
            state = trail_state(edges, incidences, pairs)
            if state is not None:
                components, closed = state
                total += 2 ** (components + closed)
        assert total == flows * 4 ** order
        print(f"  {10 ** order} local states, weighted sum {total}")


if __name__ == "__main__":
    k4 = list(combinations(range(4), 2))
    check("Five parallel edges", 2, [(0, 1)] * 5)
    check("K4 with two tripled edges", 4, k4 + [(0, 1)] * 2 + [(2, 3)] * 2)
    check("K4 with a doubled four-cycle", 4, k4 + [(0, 1), (1, 2), (2, 3), (3, 0)])
    check("K6", 6, list(combinations(range(6), 2)), full_sum=False)
