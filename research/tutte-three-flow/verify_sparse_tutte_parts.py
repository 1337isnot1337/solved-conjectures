"""Check a four-edge-connected chain with overlapping sparse bags."""

from itertools import product

from verify_two_forest_terminal_responses import (
    cayley_graph, distances, exhaust, join, remove,
)


def quartic_orientation(graph):
    """Take an Euler tour and record an outdegree-two orientation."""
    remaining = [set(row) for row in graph]
    path, circuit = [0], []
    while path:
        u = path[-1]
        if remaining[u]:
            v = min(remaining[u])
            remove(remaining, u, v)
            path.append(v)
        else:
            circuit.append(path.pop())
    arcs = set(zip(circuit, circuit[1:]))
    assert circuit[0] == circuit[-1] and len(arcs) == 2*len(graph)
    return arcs


def add_site(graph):
    graph.append(set())
    return len(graph)-1


def make_bag(base, base_arcs, ends):
    graph, arcs = [set(row) for row in base], set(base_arcs)
    used, pairs = set(), []
    for _ in range(ends):
        a, b = next((a, b) for a, b in sorted(base_arcs) if not {a, b} & used)
        used.update((a, b))
        remove(graph, a, b)
        arcs.remove((a, b))
        u, v = add_site(graph), add_site(graph)
        pairs.append((u, v))
        for i, j in [(a,u), (u,v), (v,b)]:
            join(graph, i, j)
            arcs.add((i, j))
        for source in (u, v):
            depth = distances(graph, source)
            target = next(i for i in range(len(base)) if i not in used and depth[i] >= 8)
            used.add(target)
            join(graph, source, target)
            arcs.add((source, target))
    assert all(sum((u,v) in arcs for v in row) == 2 for u, row in enumerate(graph))
    return graph, pairs


def build_chain(copies):
    base = cayley_graph()
    base_arcs = quartic_orientation(base)
    assembled, previous, ranges = [], None, []
    for j in range(copies):
        bag, pairs = make_bag(base, base_arcs, int(j > 0) + int(j < copies-1))
        mapping = {}
        if previous is not None:
            mapping.update(zip(pairs[0], previous))
        for i in range(len(bag)):
            if i not in mapping:
                mapping[i] = add_site(assembled)
        for i, row in enumerate(bag):
            for k in row:
                if i < k:
                    join(assembled, mapping[i], mapping[k])
        ranges.append([mapping[i] for i in range(len(base))])
        previous = tuple(mapping[i] for i in pairs[-1]) if j < copies-1 else None
    return assembled, ranges


def choose_star(graph, core):
    # All ordinary owners have one free leg; distances in the full chain
    # certify that adding its outside anchor preserves girth nine.
    selected = []
    for u in core:
        if (len(graph[u]) == 4 and all(len(graph[v]) == 4 for v in graph[u])
                and all(depth[u] >= 7 for _, depth in selected)):
            selected.append((u, distances(graph, u)))
            if len(selected) == 3:
                return [v for v, _ in selected]
    raise AssertionError('No three distant owners')


if __name__ == '__main__':
    for adhesion, pins, boundary in product(range(3), range(4), range(11)):
        assert 4*pins + min(3*boundary, 8*adhesion-boundary) <= 24
    copies = 5
    graph, cores = build_chain(copies)
    count = len(graph)
    size = sum(map(len, graph))//2
    assert size - 2*count == 3*(copies-1) and all(len(row) in (4,5) for row in graph)
    high = {v for v, row in enumerate(graph) if len(row)==5}
    left, right = choose_star(graph, cores[0]), choose_star(graph, cores[-1])
    # A short cycle through both stars would have to traverse four
    # distinct inter-core separators between these two terminal copies.
    assert min(distances(graph, u)[v] for u in left for v in right) >= 7
    words, corrections = exhaust(graph, left+right, high | set(left+right))
    print(f'{count} sites, {size} edges, surplus {size-2*count}.')
    print(f'{words} physical two-star words; {corrections} parity corrections.')
