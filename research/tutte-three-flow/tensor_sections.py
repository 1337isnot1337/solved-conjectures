#!/usr/bin/env python3
"""Exact 3-flow tensor contractions and divergence-section counts.

No floating point, tensor truncation, or third-party packages are used.
This verifies finite examples, not Tutte's universal existence conjecture.
"""

from collections import Counter, defaultdict
from itertools import combinations, product


def contract(left, right):
    """Contract all shared edge indices of two sparse nonnegative tensors."""
    li, lt = left
    ri, rt = right
    shared = sorted(set(li) & set(ri))
    ls = [li.index(i) for i in shared]
    rs = [ri.index(i) for i in shared]
    lk = [i for i, e in enumerate(li) if e not in shared]
    rk = [i for i, e in enumerate(ri) if e not in shared]
    buckets = defaultdict(list)
    for key, value in rt.items():
        buckets[tuple(key[i] for i in rs)].append(
            (tuple(key[i] for i in rk), value))
    result = defaultdict(int)
    for key, value in lt.items():
        prefix = tuple(key[i] for i in lk)
        for suffix, other in buckets[tuple(key[i] for i in ls)]:
            result[prefix + suffix] += value * other
    return tuple(li[i] for i in lk) + tuple(ri[i] for i in rk), dict(result)


def count(n, edges, fixed=None, divergence=None, ports=()):
    """Count orientations, optionally with incoming open ports.

    Edge value +1 follows the listed direction (u,v), and -1 reverses it.
    A port index has value +1 for incoming and -1 for outgoing flow.
    ``divergence`` fixes an integer divergence at selected vertices;
    unspecified vertices require only divergence zero modulo three.
    Return (open_indices, sparse_tensor). An empty port list gives a scalar.
    """
    fixed = fixed or {}
    divergence = divergence or {}
    incident = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        if u == v:
            raise ValueError("Delete loops first and multiply the count by 2 per loop.")
        incident[u].append((e, 1))
        incident[v].append((e, -1))
    for i, vertex in enumerate(ports, len(edges)):
        incident[vertex].append((i, -1))
    tensors = []
    for v, incidences in enumerate(incident):
        indices = tuple(e for e, _ in incidences)
        domains = [(fixed[e],) if e in fixed else (-1, 1) for e in indices]
        table = {}
        for values in product(*domains):
            d = sum(a * sign for a, (_, sign) in zip(values, incidences))
            if (d == divergence[v]) if v in divergence else (d % 3 == 0):
                table[values] = 1
        tensors.append((indices, table))
    if not tensors:
        return (), {(): 1}
    while len(tensors) > 1:
        pairs = list(combinations(range(len(tensors)), 2))
        def score(pair):
            a, b = (tensors[i] for i in pair)
            shared = set(a[0]) & set(b[0])
            return (not shared, len(a[0]) + len(b[0]) - 2 * len(shared),
                    len(a[1]) * len(b[1]))
        i, j = min(pairs, key=score)
        merged = contract(tensors[i], tensors[j])
        tensors.pop(j)
        tensors.pop(i)
        tensors.append(merged)
    indices, table = tensors[0]
    ordered = tuple(sorted(indices))
    positions = [indices.index(i) for i in ordered]
    return ordered, {tuple(key[i] for i in positions): value
                     for key, value in table.items()}


def scalar(n, edges, **kwargs):
    indices, tensor = count(n, edges, **kwargs)
    assert not indices
    return tensor.get((), 0)


def find_orientation(n, edges):
    """Recover a certificate by exact restriction to positive tensor sections."""
    fixed = {}
    if scalar(n, edges) == 0:
        return None
    for e in range(len(edges)):
        fixed[e] = -1
        if scalar(n, edges, fixed=fixed) == 0:
            fixed[e] = 1
    values = tuple(fixed[e] for e in range(len(edges)))
    d = [0] * n
    for (u, v), x in zip(edges, values):
        d[u] += x
        d[v] -= x
    assert all(x % 3 == 0 for x in d)
    return values, tuple(d)


def components(vertices, edges):
    vertices = set(vertices)
    adjacency = {v: set() for v in vertices}
    inside = [(u, v) for u, v in edges if u in vertices and v in vertices]
    for u, v in inside:
        adjacency[u].add(v)
        adjacency[v].add(u)
    result = []
    while vertices:
        component = {vertices.pop()}
        stack = list(component)
        while stack:
            for v in adjacency[stack.pop()] & vertices:
                vertices.remove(v)
                component.add(v)
                stack.append(v)
        edge_count = sum(u in component and v in component for u, v in inside)
        result.append((component, edge_count))
    return result


def permanent(matrix):
    """Subset dynamic programming with arbitrary-precision integer counts."""
    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError("The permanent requires a square matrix.")
    dp = {0: 1}
    for row in matrix:
        new = defaultdict(int)
        for mask, value in dp.items():
            for j, weight in enumerate(row):
                if not mask >> j & 1 and weight:
                    new[mask | (1 << j)] += value * weight
        dp = new
    return dp.get((1 << n) - 1, 0)


def bisection_count(n, edges, positive):
    """The proved section formula: 2**(unicyclic components) * permanent(M)."""
    if any(sum(v in e for e in edges) != 5 for v in range(n)):
        raise ValueError("This section formula is for loopless 5-regular graphs.")
    positive = set(positive)
    if 2 * len(positive) != n:
        return 0
    sides = [components(positive, edges), components(set(range(n)) - positive, edges)]
    if any(m > len(vs) for side in sides for vs, m in side):
        return 0
    trees = [[vs for vs, m in side if m == len(vs) - 1] for side in sides]
    cycles = sum(m == len(vs) for side in sides for vs, m in side)
    assert len(trees[0]) == len(trees[1])
    matrix = [[sum((u in a and v in b) or (v in a and u in b) for u, v in edges)
               for b in trees[1]] for a in trees[0]]
    return (1 << cycles) * permanent(matrix)


def hall_graph():
    block = [(i, 5 + (5 * i + k) % 8) for i in range(5) for k in range(5)]
    block += [(5 + j, 6 + j) for j in range(0, 8, 2)]
    return block + [(u + 13, v + 13) for u, v in block] + [(i, i + 13) for i in range(6, 13)]


def hall_block_census():
    """Independent enumeration: five stars, then four independent pair edges."""
    star_states = []
    for i in range(5):
        states = []
        for directions in product((-1, 1), repeat=5):
            if sum(directions) % 3:
                continue
            d = [0] * 8
            for k, x in enumerate(directions):
                d[(5*i+k) % 8] -= x
            states.append(tuple(d))
        star_states.append(states)
    pair_states = []
    for directions in product((-1, 1), repeat=4):
        d = [0] * 8
        for j, x in enumerate(directions):
            d[2*j] += x
            d[2*j+1] -= x
        pair_states.append(tuple(d))
    result = Counter()
    for stars in product(*star_states):
        d = [sum(star[v] for star in stars) for v in range(8)]
        for pairs in pair_states:
            residue = [(a+b) % 3 for a, b in zip(d, pairs)]
            if residue[0] == 0 and all(residue[1:]):
                result[tuple(1 if x == 1 else -1 for x in residue[1:])] += 1
    return dict(result)


def check_maximum_cut():
    """The unique maximum-cut bisection of the Hall graph has zero section."""
    block = hall_graph()[:29]
    common = ((0, 1), (0, 2), (2, 4), (1, 4))
    edge_set = {frozenset(edge) for edge in block}
    for j, pair in enumerate(common):
        a, b = 5 + 2*j, 6 + 2*j
        assert frozenset((a, b)) in edge_set
        for v in pair:
            assert frozenset((v, a)) in edge_set and frozenset((v, b)) in edge_set
    sizes = {mask: sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in block)
             for mask in range(1 << 13)}
    optimum = max(sizes.values())
    winners = {mask for mask, size in sizes.items() if size == optimum}
    standard = (1 << 5) - 1
    assert optimum == 25
    assert winners == {standard, ((1 << 13) - 1) ^ standard}
    bad = set(range(5)) | set(range(18, 26))
    edges = hall_graph()
    assert sum((u in bad) != (v in bad) for u, v in edges) == 57
    assert bisection_count(26, edges, bad) == 0
    print("Maximum cut: block optimum 25 with two colorings; full optimum 57 has zero section.")


def brute(n, edges, divergence=None):
    divergence = divergence or {}
    result = 0
    for values in product((-1, 1), repeat=len(edges)):
        d = [0] * n
        for (u, v), x in zip(edges, values):
            d[u] += x
            d[v] -= x
        result += all((x == divergence[v]) if v in divergence else (x % 3 == 0)
                      for v, x in enumerate(d))
    return result


def main():
    # A nonzero four-port tensor can have just one boundary type; four-edge
    # connectivity is absent from this control and cannot be omitted.
    cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
    _, boundary = count(4, cycle, ports=tuple(range(4)))
    assert boundary == {(-1, 1, -1, 1): 1, (1, -1, 1, -1): 1}
    permuted = {(s[0], s[1], s[3], s[2]): value for s, value in boundary.items()}
    assert sum(value * permuted.get(tuple(-x for x in s), 0)
               for s, value in boundary.items()) == 0
    print("Four-port cycle: nonzero tensors can have zero gluing contraction.")

    # Exhaust every divergence section of K6, not just the total.
    complete = list(combinations(range(6), 2))
    section_sum = 0
    for side in combinations(range(6), 3):
        divergence = {v: 3 if v in side else -3 for v in range(6)}
        expected = brute(6, complete, divergence)
        actual = bisection_count(6, complete, side)
        assert expected == actual == scalar(6, complete, divergence=divergence)
        section_sum += actual
    assert section_sum == scalar(6, complete) == brute(6, complete)
    print("K6: all 20 bisection sections checked; total", section_sum)

    # Two vertices and five parallel edges check edge multiplicities.
    parallel = [(0, 1)] * 5
    assert bisection_count(2, parallel, {0}) == 5
    assert scalar(2, parallel) == brute(2, parallel) == 10
    check_maximum_cut()

    edges = hall_graph()
    bad_side = set(range(5)) | set(range(18, 26))
    bad_divergence = {v: 3 if v in bad_side else -3 for v in range(26)}
    assert bisection_count(26, edges, bad_side) == 0
    assert scalar(26, edges, divergence=bad_divergence) == 0
    total = scalar(26, edges)
    block_tensor = count(13, edges[:29], ports=tuple(range(6, 13)))[1]
    independent = hall_block_census()
    assert block_tensor == independent
    assert total == sum(value * value for value in independent.values()) == 7369824
    orientation, d = find_orientation(26, edges)
    side = {v for v in range(26) if d[v] == 3}
    good_section = bisection_count(26, edges, side)
    assert good_section == scalar(26, edges, divergence=dict(enumerate(d))) > 0
    print("Hall control: total", total, "; prescribed section 0; recovered section", good_section)
    print("Recovered positive-divergence vertices:", sorted(side))
    print("Recovered edge directions (+1 follows listed edge):", list(orientation))


if __name__ == "__main__":
    main()
