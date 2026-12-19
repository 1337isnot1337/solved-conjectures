#!/usr/bin/env python3
"""Exact controls for the five-port support and terminal-capacity arguments."""

from collections import Counter
from itertools import combinations, product

from core_cone import cut_minimum
from tensor_sections import count


def verify_graph(n, edges, root):
    degree = [sum(v in e for e in edges) for v in range(n)]
    assert degree[root] == 5
    assert sum(d % 2 for d in degree) <= 6
    assert cut_minimum(n, edges)[0] >= 5
    incident = [i for i, e in enumerate(edges) if root in e]
    census = Counter()
    for values in product((-1, 1), repeat=len(edges)):
        inward = [0] * n
        for (u, v), x in zip(edges, values):
            inward[u] -= x
            inward[v] += x
        if all((abs(inward[v]) == 3) if degree[v] % 2 else (inward[v] == 0)
               for v in range(n)):
            boundary = tuple(values[e] if edges[e][0] == root else -values[e]
                             for e in incident)
            census[boundary] += 1
    vertices = [v for v in range(n) if v != root]
    position = {v: i for i, v in enumerate(vertices)}
    inner = [(position[u], position[v]) for u, v in edges if root not in (u, v)]
    ports = [position[edges[e][1] if edges[e][0] == root else edges[e][0]]
             for e in incident]
    even = {position[v]: 0 for v in vertices if degree[v] % 2 == 0}
    _, tensor = count(n - 1, inner, divergence=even, ports=ports)
    assert tensor == dict(census)
    assert len(tensor) == 10 and all(value > 0 for value in tensor.values())
    signature = [tensor[tuple(-1 if i == j else 1 for i in range(5))]
                 for j in range(5)]
    print(f'{n} vertices, root {root}: all prescribed coordinates positive:', signature)
    return ports, inner, vertices


def verify_six_vertex_sections(edges, root):
    """Check the constructive six-vertex section against every residual cut."""
    assert all(sum(v in e for e in edges) == 5 for v in range(6))
    assert cut_minimum(6, edges)[0] == 5
    multiplicity = Counter(tuple(sorted(e)) for e in edges)

    def m(u, v):
        return multiplicity[tuple(sorted((u, v)))]

    assert max(multiplicity.values()) <= 2
    incident = [i for i, edge in enumerate(edges) if root in edge]
    branches = set()
    for minority in incident:
        z = next(x for x in edges[minority] if x != root)
        remaining = set(range(6)) - {root, z}
        a = m(root, z)
        if a == 2:
            v = min(remaining, key=lambda x: (m(root, x) + m(z, x), x))
            branches.add('double minority')
        else:
            nonneighbors = {x for x in remaining if m(root, x) == 0}
            if nonneighbors:
                v = min(nonneighbors)
                branches.add('single minority, root nonneighbor')
            else:
                v = min(remaining, key=lambda x: (m(z, x), x))
                branches.add('single minority, all root neighbors')
        assert m(root, v) <= 1
        assert a + m(root, v) + m(z, v) <= 3
        inward = [-3 if x in {root, z, v} else 3 for x in range(6)]
        residual = {x: inward[x] - m(root, x) + 2 * (x == z)
                    for x in range(6) if x != root}
        inner = [e for e in edges if root not in e]
        terminals = list(residual)
        assert sum(residual.values()) == 0
        for mask in range(1 << 5):
            shore = {x for i, x in enumerate(terminals) if mask >> i & 1}
            cut = sum((u in shore) != (v in shore) for u, v in inner)
            assert abs(sum(residual[x] for x in shore)) <= cut
        fixed = {i: (1 if edges[i][0] == root else -1)
                 * (-1 if i == minority else 1) for i in incident}
        indices, section = count(6, edges, fixed=fixed,
                                 divergence={x: -inward[x] for x in range(6)})
        assert not indices and section.get((), 0) > 0
    return branches


def verify_balanced_blocker_repair():
    """A simple essential core with a nonempty balanced tight blocker."""
    octahedron = [e for e in combinations(range(6), 2)
                  if e not in {(0, 1), (2, 3), (4, 5)}]
    edges = octahedron + [(u + 6, v + 6) for u, v in octahedron]
    edges += [(v, v + 6) for v in range(6)]
    assert len(set(edges)) == len(edges)
    assert all(sum(v in e for e in edges) == 5 for v in range(12))
    anchored_six_cuts = []
    for mask in range(1, (1 << 12) - 1):
        shore = {v for v in range(12) if mask >> v & 1}
        cut = sum((u in shore) != (v in shore) for u, v in edges)
        assert cut >= 5
        if cut == 5:
            assert len(shore) in (1, 11)
        if cut == 6 and 6 in shore and 0 not in shore:
            anchored_six_cuts.append(shore)
    block = set(range(6, 12))
    assert anchored_six_cuts == [block]

    terminals = set(range(1, 12))
    capacities, h_values = {}, {}
    for mask in range(1 << 11):
        shore = frozenset(v for v in terminals if mask >> (v - 1) & 1)
        h = 4 * len(shore) - sum(u in shore and v in shore for u, v in edges)
        h -= 6 in shore
        h_values[shore] = h
        capacities[shore] = h // 3

    def feasible(selected):
        return all(len(selected & shore) <= bound
                   for shore, bound in capacities.items())

    selected = {1, 2, 6, 7, 9}
    assert feasible(selected)
    assert not any(feasible(selected | {v}) for v in terminals - selected)
    tight = [shore for shore, bound in capacities.items()
             if shore and len(selected & shore) == bound]
    balanced = [shore for shore in tight if 2 * len(selected & shore) == len(shore)]
    assert balanced == [block]
    other = frozenset({1, 3, 6, 7, 9})
    assert other in tight
    assert capacities[frozenset(block | other)] - len(selected & (block | other)) == 1
    p, u, v = 9, 10, 3
    assert p in selected & (block & other)
    assert u in (block - other) - selected
    assert v in (other - block) - selected
    assert all((p in shore) == (u in shore) and v not in shore for shore in balanced)
    augmented = (selected - {p}) | {u, v}
    assert len(augmented) == 6 and feasible(augmented)
    zero_sets = [shore for shore, h in h_values.items()
                 if h == 3 * len(selected & shore)]
    zero_union = set().union(*zero_sets)
    assert zero_union == selected and len(zero_union) == 5
    assert u not in zero_union and v not in zero_union
    assert all(len(augmented & shore) <= capacities[shore] for shore in zero_sets)
    residual = {shore: h - 3 * len(selected & shore)
                for shore, h in h_values.items()}
    decomposition_controls = {
        8: ({1, 2, 6, 7, 8, 9}, [{9}, {1, 2}], {6, 7, 8}),
        10: ({6, 7, 9, 10}, [{7}], {6, 9, 10}),
        11: ({6, 7, 9, 11}, [{7}], {6, 9, 11}),
    }
    for vertex, (expected_region, expected_pieces, expected_remainder) in (
            decomposition_controls.items()):
        ones = [s for s, value in residual.items() if vertex in s and value == 1]
        region = frozenset.intersection(*ones)
        assert region == expected_region
        complements = [region - s for s, value in residual.items()
                       if s <= region and vertex in s and value == 2]
        pieces = [d for d in complements if not any(d < other for other in complements)]
        assert set(pieces) == set(map(frozenset, expected_pieces))
        remainder = region - set().union(*pieces)
        assert remainder == expected_remainder
        assert all(not a & b and not any((u in a and v in b) or (v in a and u in b)
                                        for u, v in edges)
                   for a, b in combinations(pieces, 2))
        assert residual[remainder] == len(pieces) + 1
        for piece in pieces:
            cross = sum((u in piece and v in remainder) or (v in piece and u in remainder)
                        for u, v in edges)
            assert residual[piece] == cross - 1
        outside = sum((u in remainder and v not in region)
                      or (v in remainder and u not in region) for u, v in edges)
        assert sum(1 - residual[d] for d in pieces) == (
            3 * (len(remainder - selected) - len(remainder & selected))
            - 2 * (6 in remainder) - 2 + outside)
        permitted = {removed for removed in selected & region
                     if feasible((selected - {removed}) | {vertex})}
        assert permitted == selected & remainder
    print('Verified residual-one blocker decompositions and all resulting swaps '
          'on the existing 12-vertex control.')
    fixed = {i: (-1 if e == (0, 6) else 1)
             for i, e in enumerate(edges) if 0 in e}
    indices, section = count(12, edges, fixed=fixed,
                            divergence={v: -3 if v in augmented else 3
                                        for v in range(12)})
    assert not indices and section == {(): 1}
    print('Verified balanced and nontrivial zero-residual blockers, their repair, '
          'and a positive section on 12 vertices.')


def main():
    core = [(0, 1)] * 2 + [(0, 2)] * 2 + [(0, 3)]
    core += [(1, 2)] + [(1, 3)] * 2 + [(2, 3)] * 2
    ports, edges, vertices = verify_graph(4, core, 0)
    # The unique port at vertex3 is the minority: two of the three
    # integer-divergence choices are blocked, so the existence argument
    # cannot simply take an arbitrary choice.
    sign = [1, 1, 1, 1, -1]
    blocked = set()
    for r in range(3):
        d = [3 if i != r else -3 for i in range(3)]
        for v, value in zip(ports, sign):
            d[v] -= value
        for mask in range(1 << 3):
            cut = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges)
            if abs(sum(d[v] for v in range(3) if mask >> v & 1)) > cut:
                blocked.add(vertices[r])
    assert blocked == {1, 2}
    print('Verified the sharp two-blocked-choice control.')

    # Replacing vertex1 by a two-vertex almost-even fragment creates
    # a nontrivial five-cut. Prescribe the root on either side of that cut.
    joined = [(0, 2)] * 2 + [(0, 3)] + [(2, 3)] * 2
    joined += [(1, 4)] * 3 + [(0, 1)] * 2 + [(2, 4)] + [(3, 4)] * 2
    verify_graph(5, joined, 0)
    verify_graph(5, joined, 1)

    complete = list(combinations(range(6), 2))
    switched = [e for e in complete if e not in {(0, 3), (1, 2)}]
    switched += [(0, 1), (2, 3)]
    branches = set()
    for six_core in (complete, switched):
        verify_graph(6, six_core, 0)
        branches |= verify_six_vertex_sections(six_core, 0)
    assert branches == {'double minority', 'single minority, root nonneighbor',
                        'single minority, all root neighbors'}
    print('Verified all three six-vertex construction cases by cuts and exact sections.')

    # K6 has five odd terminals after removing the root. Verify the
    # rounded-capacity defect while still finding all feasible sections.
    terminals = set(range(5))
    inner = list(combinations(range(5), 2))
    capacities, h = {}, {}
    for mask in range(1 << 5):
        subset = {v for v in range(5) if mask >> v & 1}
        c = sum((u in subset) != (v in subset) for u, v in inner)
        b = len(subset) - 2 * (0 in subset)
        h_twice = 3 * len(subset) + c + b
        assert h_twice % 2 == 0
        h[frozenset(subset)] = h_twice // 2
        capacities[frozenset(subset)] = h_twice // 6
    x, y = frozenset((0, 1, 2)), frozenset((0, 1, 3))
    assert [capacities[s] for s in (x, y, x & y, x | y)] == [2, 2, 2, 3]
    feasible = [set(p) for p in combinations(terminals, 3)
                if all(len(set(p) & x) <= u for x, u in capacities.items())]
    assert feasible == [set(p) for p in combinations(range(1, 5), 3)]
    print('Verified K6 rounding defect and its four feasible divergence sections.')

    partial = {0, 1}
    assert all(len(partial & s) <= u for s, u in capacities.items())
    assert all(any(len((partial | {v}) & s) > u for s, u in capacities.items())
               for v in terminals - partial)
    assert capacities[x] == len(partial & x)
    assert capacities[y] == len(partial & y)
    assert capacities[x | y] - len(partial & (x | y)) == 1
    assert capacities[x & y] - len(partial & (x & y)) == 0
    slack = h[x] + h[y] - h[x | y] - h[x & y]
    cross = sum((u in x-y and v in y-x) or (v in x-y and u in y-x)
                for u, v in inner)
    assert slack == cross == 1
    assert [h[s] % 3 for s in (x, y, x | y, x & y)] == [2, 2, 0, 0]
    print('Verified the maximal partial choice and exact one-edge crossing certificate.')

    residual = {s: h[s] - 3 * len(partial & s) for s in h}
    private = {v for v in terminals - partial
               if all(v not in s for s, value in residual.items() if value <= 1)}
    assert private == {2, 3, 4}
    swaps = 0
    for vertex in private:
        family = [s for s, value in residual.items() if vertex in s and value <= 2]
        assert family
        assert all(residual[a | b] == residual[a & b] == 2
                   for a in family for b in family)
        minimum = frozenset.intersection(*family)
        assert minimum == frozenset(partial | {vertex})
        assert residual[minimum] == 2 and partial & minimum
        for removed in partial & minimum:
            swapped = (partial - {removed}) | {vertex}
            assert all(len(swapped & s) <= bound for s, bound in capacities.items())
            swaps += 1
    assert swaps == 6
    print('Verified all six residual-two single swaps on the existing K6 control.')

    p, u, v = 0, 2, 3
    assert p in partial & (x & y)
    assert u in (terminals - partial) & (x - y)
    assert v in (terminals - partial) & (y - x)
    augmented = (partial - {p}) | {u, v}
    assert all(len(augmented & s) <= bound for s, bound in capacities.items())
    print('Verified the candidate exchange triple and its full augmentation on K6.')
    verify_balanced_blocker_repair()


if __name__ == '__main__':
    main()
