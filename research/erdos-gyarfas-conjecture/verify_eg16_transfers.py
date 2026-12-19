"""Exhaustive controls for integral four-cycle identities. See EG16-MODULAR-TRANSFERS.md."""

from collections import defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

import networkx as nx


def cycles(g, edges):
    """Distinct simple cycles by least start and orientation."""
    graph = [[] for _ in g]
    for i, (u, v) in enumerate(edges):
        graph[u].append((v, 1 << i))
        graph[v].append((u, 1 << i))
    for s in g:
        for first, e in graph[s]:
            if first <= s:
                continue
            stack = [(first, (1 << s) | (1 << first), e)]
            while stack:
                v, mask, path = stack.pop()
                for u, bit in graph[v]:
                    if u == s and v > first:
                        yield path | bit, mask
                    if u > s and not mask >> u & 1:
                        stack.append((u, mask | (1 << u), path | bit))


def bits(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length() - 1
        mask ^= one


def check_projections(s, t, monitored, n, size, cuts):
    """Test the affine binary span and, in cubic graphs, every unused path."""
    pivots = {}
    for cycle in monitored:
        x = cycle ^ monitored[0]
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    assert len(pivots) == size - n + 1
    if cuts is None:
        return
    separating = [c for shore, c in cuts if (shore >> s ^ shore >> t) & 1]
    blocked = 0
    for c in separating:
        blocked |= c
    # Each monitored cycle omits precisely one edge on each separating cut.
    # Build all sets satisfying that condition without ordering the cuts.
    options = {0}
    for c in separating:
        options = {
            x | (1 << e)
            for x in options for e in bits(c)
            if (x & c) in (0, 1 << e)
        }
    options = {x for x in options if all((x & c).bit_count() == 1 for c in separating)}
    assert {blocked & ~x for x in monitored} == options


def check(g):
    n = len(g)
    edges = list(g.edges)
    cubic = all(d == 3 for _, d in g.degree)
    star = [0] * n
    for i, (a, b) in enumerate(edges):
        star[a] |= 1 << i
        star[b] |= 1 << i
    all_vertices = (1 << n) - 1

    @cache
    def pairs(vertices):
        return sum(1 << (a * n + b) for a, b in combinations(bits(vertices), 2))

    all_pairs = pairs(all_vertices)
    found = [0] * len(edges)
    used_pairs = defaultdict(int)
    cycles_list = list(cycles(g, edges))
    # In a sum of two cycle vectors, xor is the set with coefficient 1.
    # The remaining nonzero coordinates, with coefficient 2, form the intersection.
    grouped = defaultdict(dict)
    for i, (c, vc) in enumerate(cycles_list):
        if cubic:
            for v in bits(vc):
                used_pairs[v, star[v] & c] |= pairs(vc ^ (1 << v))
        for d, vd in cycles_list[:i + 1]:
            group = grouped[c ^ d]
            common = c & d
            shared = vc & vd
            if common in group:
                assert group[common] == shared
                continue
            for prior, both in group.items():
                e = common ^ prior
                if e.bit_count() == 1:
                    found[e.bit_length() - 1] |= pairs(shared & both)
            group[common] = shared
    union = 0
    for i, (a, b) in enumerate(edges):
        union |= found[i] & pairs(all_vertices ^ (1 << a) ^ (1 << b))
    assert union == all_pairs

    three_cuts = None
    if cubic:
        for v in g:
            for a, b in combinations(bits(star[v]), 2):
                assert used_pairs[v, (1 << a) | (1 << b)] == pairs(all_vertices ^ (1 << v))
        possible = [all_pairs] * len(edges)
        cuts = [0]
        for incidence in star[:-1]:
            cuts += [x ^ incidence for x in cuts]
        three_cuts = []
        for shore, cut in enumerate(cuts):
            if cut.bit_count() != 3:
                continue
            three_cuts.append((shore, cut))
            same = pairs(shore) | pairs(all_vertices ^ shore)
            for e in bits(cut):
                possible[e] &= same
        assert found == possible, (nx.to_graph6_bytes(g), found, possible)
    for s, t in combinations(range(n), 2):
        st = (1 << s) | (1 << t)
        monitored = [x for x, v in cycles_list if v & st == st]
        check_projections(s, t, monitored, n, len(edges), three_cuts)
    return len(cycles_list), all_pairs.bit_count(), sum(row.bit_count() for row in found)


def run(name, graphs):
    totals = [0, 0, 0, 0]
    for g in graphs:
        if len(g) < 4 or min(dict(g.degree).values()) < 3 or nx.node_connectivity(g) < 3:
            continue
        totals[0] += 1
        for j, value in enumerate(check(nx.convert_node_labels_to_integers(g)), 1):
            totals[j] += value
    print(name, *totals, flush=True)


if __name__ == "__main__":
    print("input 3-connected-graphs simple-cycles vertex-pairs isolated-edge-tests")
    run("atlas", nx.graph_atlas_g())
    for filename in sys.argv[1:]:
        data = nx.read_graph6(Path(filename))
        run(filename, [data] if isinstance(data, nx.Graph) else data)
