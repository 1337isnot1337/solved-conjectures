"""Small, deterministic checks of the two arguments for Erdős #611.

Uses only the standard library and the sibling bitset graph implementation.
The asymptotic existence estimates are proved in the text.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from check_phase_construction import Graph, bits, members


def colored_edges(graph, u, v, equal=False):
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            if (i == j) == equal:
                graph.join([x], [y])


def check_parts(graph, leaves, others, b):
    mask = bits(x for part in leaves for x in part)
    assert not any(graph.adj[x] & mask for x in members(mask))
    for color in range(b):
        guard = bits(group[color] for group in others)
        wrong = bits(x for part in leaves for j, x in enumerate(part) if j != color)
        assert not any(graph.adj[x] & (guard | wrong) for x in members(guard))
        assert not mask & guard
    flat = [v for part in leaves + others for v in part]
    assert len(set(flat)) == len(flat) == len(graph.adj)


def domination(graph, trace):
    out = 0
    for x in members(trace):
        out |= graph.adj[x]
    return out


def inner(stats):
    # Two placements share two leaf positions, and their third position differs.
    # All eight index graphs on three sites are tested. The little local
    # graph has a matching from leaves to guards of the corresponding color.
    for b, w in [(2, 1), (3, 1), (2, 2)]:
        for pattern in range(8):
            h = Graph()
            h.vertices(3)
            for j, (u, v) in enumerate(combinations(range(3), 2)):
                if pattern & (1 << j):
                    h.join([u], [v])
            designated = [v for v in range(3)
                          if all(h.adj[x] & (1 << y)
                                 for x, y in combinations(members(h.adj[v]), 2))]
            budget = max((domination(h, t) & bits(designated)).bit_count()
                         for t in h.all_maximal())

            g = Graph()
            leaves = [g.vertices(b) for _ in range(4)]
            guards, blocks, private, selectors = [], [], {}, {}
            # Use a distinct guard group at each block, with the extra
            # cross-placement conflicts at the coinciding leaf positions.
            points = [(0, 1, 2), (1, 0, 3)]
            seen = {}
            for p, sites in enumerate(points):
                blocks.append([])
                for i, x in enumerate(sites):
                    group = g.vertices(b)
                    guards.append(group)
                    colored_edges(g, leaves[x], group, equal=True)
                    if x in seen:
                        colored_edges(g, group, seen[x])
                    seen[x] = group
                    blocks[p].append((leaves[x], group))
                    for j in range(w):
                        private[p, i, j] = g.vertices(b)
                for j in range(3 * w):
                    selectors[p, j] = g.vertices(b)

            for (p, i, _), u in private.items():
                for j in members(h.adj[i]):
                    leaf, guard = blocks[p][j]
                    colored_edges(g, u, leaf, equal=True)
                    colored_edges(g, u, guard)
            for ((p, i, _), u), ((q, j, _), v) in combinations(private.items(), 2):
                if p != q or i == j or h.adj[i] & (1 << j):
                    colored_edges(g, u, v)
            for u, v in combinations(selectors.values(), 2):
                colored_edges(g, u, v)
            for (p, _), u in selectors.items():
                for x, leaf in enumerate(leaves):
                    if x not in points[p]:
                        colored_edges(g, u, leaf, equal=True)
                for _, guard in blocks[1 - p]:
                    colored_edges(g, u, guard)
                for (q, _, _), v in private.items():
                    if p != q:
                        colored_edges(g, u, v)
            check_parts(g, leaves, guards + list(private.values())
                        + list(selectors.values()), b)

            # Extending a private trace to a maximal private trace cannot
            # reduce the set of dominated leaf copies.
            for trace in g.all_maximal(bits(x for u in private.values() for x in u)):
                colors = {j for u in private.values() for j, x in enumerate(u)
                          if trace & (1 << x)}
                dom = domination(g, trace)
                stats["private traces"] += 1
                if len(colors) <= 1:
                    assert all((dom & bits(part)).bit_count() <= 1 for part in leaves)
                    continue
                phases = {p for (p, i, j), u in private.items() if bits(u) & trace}
                assert len(phases) == 1
                p, = phases
                repeated = bits(i for (q, i, j), u in private.items()
                                if q == p and (bits(u) & trace).bit_count() >= 2)
                assert not domination(h, repeated) & repeated
                lost = bits(i for i in designated
                            if (bits(blocks[p][i][0]) & dom).bit_count() >= 2)
                assert not lost & ~domination(h, repeated)
                assert lost.bit_count() <= budget
                stats["charged sites"] += lost.bit_count()

            # Every intended full-color choice must be maximal in the entire
            # graph, including names and guard addresses of other placements.
            for p in range(2):
                local = [g.all_maximal(bits(a + d)) for a, d in blocks[p]]
                assert all(len(a) == 2**b for a in local)
                for jset in h.all_maximal():
                    jj = list(members(jset))
                    for choices in product(range(w), repeat=len(jj)):
                        base = bits(x for i, j in zip(jj, choices) for x in private[p, i, j])
                        for j in range(3 * w):
                            selected = base | bits(selectors[p, j])
                            for sets in product(*(local[i] for i in jj)):
                                assert g.maximal(selected | sum(sets), g.universe())
                                stats["inner lifts"] += 1


def word_tuples(stats):
    # Small word graphs test partial color choices and cyclic shifts.
    for b, sides, r, d, copies in [(3, 2, 2, 1, 1), (4, 3, 1, 0, 2), (2, 2, 3, 1, 1)]:
        g = Graph()
        leaves = [g.vertices(b) for _ in range(r * sides)]
        words = list(product(range(sides), repeat=r))
        names = {(p, j, y, z): g.vertices(b) for p in range(2)
                 for j in range(sides) for y in words for z in range(copies)}

        def site(p, i, a):
            return i * sides + (a + p) % sides

        for (p, _, y, _), group in names.items():
            for i, a in enumerate(y):
                colored_edges(g, group, leaves[site(p, i, a)], equal=True)
        for ((p, j, y, _), u), ((q, k, x, _), v) in combinations(names.items(), 2):
            if p != q or j == k or sum(a != e for a, e in zip(y, x)) > d:
                colored_edges(g, u, v)
        check_parts(g, leaves, list(names.values()), b)

        for mask in g.all_maximal(bits(x for u in names.values() for x in u)):
            selected = {key: bits(u) & mask for key, u in names.items() if bits(u) & mask}
            multi = [key for key, v in selected.items() if v.bit_count() > 1]
            if multi:
                assert len({p for p, j, y, z in selected}) == 1
                for p, j, _, _ in multi:
                    assert sum(k == j for q, k, x, z in selected) == 1
                letters = [y for p, j, y, z in multi]
                assert sum(len(set(t)) > 1 for t in zip(*letters)) <= (sides - 1) * d
            dom = domination(g, mask)
            need = (r - (sides - 1) * d) * (sides - 1)
            assert sum((dom & bits(u)).bit_count() <= sides for u in leaves) >= need
            stats["word traces"] += 1

        for bad in range(1 << r):
            if bad.bit_count() > d:
                continue
            used = 0
            for p, y, z in product(range(2), words, range(copies)):
                sel = 0
                for j in range(sides):
                    shift = tuple((a + j * ((bad >> i) & 1)) % sides
                                  for i, a in enumerate(y))
                    sel |= bits(names[p, j, shift, z])
                assert not used & sel
                used |= sel
                live = bits(x for i in range(r) if not bad & (1 << i)
                            for a in range(sides) if a != y[i]
                            for x in leaves[site(p, i, a)])
                assert g.maximal(sel | live, g.universe())
                stats["word lifts"] += 1
            assert used == bits(x for u in names.values() for x in u)


def threshold(stats):
    # The hyperedges form a loose 4-cycle. Edge zero
    # shares a point with each neighboring edge. The local base graph
    # is a matching on two independent parts, with two copies per vertex.
    rng = Random(611)
    for m in (2, 3):
        g = Graph()
        fibres = [g.vertices(m) for _ in range(12)]
        edges = [(i, (i + 1) % 4, 4 + 2 * i, 5 + 2 * i) for i in range(4)]
        for x, y in combinations(range(12), 2):
            count = sum(x in edge and y in edge for edge in edges)
            assert count <= 1
            if not count:
                g.join(fibres[x], fibres[y])
        groups = []
        for edge in edges:
            by_index = [rng.sample(fibres[v], m) for v in edge]
            cliques = list(zip(*by_index))
            for clique in cliques:
                g.join(clique, clique)
            groups.append(cliques)

        global_sets = set(g.all_maximal())
        assert min(x.bit_count() for x in global_sets) == m
        for mask in global_sets:
            sites = {v for v, group in enumerate(fibres) if mask & bits(group)}
            assert any(sites <= set(edge) for edge in edges)
            stats["global maximal sets"] += 1
        for edge, cliques in zip(edges, groups):
            vertices = [x for v in edge for x in fibres[v]]
            local = g.all_maximal(bits(vertices))
            assert len(local) == 4**m
            for mask in local:
                if sum(bool(mask & bits(fibres[v])) for v in edge) >= 2:
                    assert mask in global_sets
                    stats["local to global"] += 1
            for pattern in range(1 << len(vertices)):
                w = bits(vertices[i] for i in members(pattern))
                bad = [(i, a) for i, clique in enumerate(cliques) for a in (0, 2)
                       if bits(clique[a:a + 2]) & w != bits(clique[a:a + 2])]
                # The matching has transversal number two. At most one bad
                # vertex leaves a good choice of base vertex in every edge.
                if len(bad) < 2:
                    sel = 0
                    for i, clique in enumerate(cliques):
                        a = 2 if (i, 0) in bad else 0
                        sel |= 1 << clique[a + (i % 2)]
                    assert not sel & ~w and sel in global_sets
                    stats["dense-set lifts"] += 1
                stats["local subsets"] += 1

    # Compare the exact probability of all specified misses in a single
    # fibre with the product upper bound used before the hypergraph step.
    for m in range(1, 30):
        for occupied in range(m + 1):
            for j in range(1, m + 1):
                assert comb(m - occupied, j) * m**j <= comb(m, j) * (m - occupied)**j
                stats["sampling bounds"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    counts = Counter()
    inner(counts)
    word_tuples(counts)
    threshold(counts)
    for name, value in sorted(counts.items()):
        print(f"{name} = {value:,}")
