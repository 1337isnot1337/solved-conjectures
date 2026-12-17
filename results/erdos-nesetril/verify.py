"""Check the clique inequality and the center reductions on the Graph Atlas."""
from fractions import Fraction
from functools import cache

import networkx as nx


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def clique_checks(adj):
    """Enumerate all subsets, using independent color classes to compute chi."""
    m = len(adj)
    full = (1 << m) - 1
    cliques = []
    independent = [[] for _ in adj]
    for mask in range(1, full + 1):
        vertices = tuple(indices(mask))
        if all((mask & adj[i]).bit_count() == len(vertices) - 1 for i in vertices):
            cliques.append(vertices)
        if all(not mask & adj[i] for i in vertices):
            independent[vertices[0]].append(mask)

    @cache
    def chromatic(mask):
        if not mask:
            return 0
        first = next(indices(mask))
        return 1 + min(chromatic(mask ^ part) for part in independent[first]
                       if part & mask == part)

    chi = chromatic(full)
    degree = [row.bit_count() for row in adj]

    def maximum(c):
        wt = [Fraction(1, c - 1 - d) for d in degree]
        return max((sum(wt[v] for v in clique) for clique in cliques), default=0)

    for h in (2, Fraction(5, 2), 3, 4, Fraction(13, 2), 17):
        require(maximum(m + h) >= min(1, Fraction(2 * chi - m, h)), (adj, h))

    # A counterexample with k = chi - 1 needs strictness at or below this c.
    k = chi - 1
    c = 2 * k + 2 - max(0, m - 2 * k)
    if k >= 0 and all(c > 1 + d for d in degree):
        require(maximum(c) >= 1, (adj, c))


def check_all_center_cliques(pairs, closed, deg, d, a):
    """Each crossing edge is ordered with the center first."""
    count = 0
    terminal = 0

    def extend(candidates, size, loads):
        nonlocal count, terminal
        if not candidates:
            terminal += 1
        for i in indices(candidates):
            candidates ^= 1 << i
            x = pairs[i][1]
            loads[x] += 1
            r = max(loads)
            site = loads.index(r)
            s = deg[site]
            bound = s*d - (s-r) + r*(d-s) + min(r, a-r)*(d-1)
            require(size + 1 <= bound, (pairs, size, r, s))
            count += 1
            extend(candidates & closed[i], size + 1, loads)
            loads[x] -= 1

    extend((1 << len(pairs)) - 1, 0, [0] * len(deg))
    return count, terminal


def center_checks(adj):
    d = max(map(int.bit_count, adj), default=0)
    counts = [0] * 6
    if d < 2:
        return counts
    full = (1 << len(adj)) - 1
    vertices = range(len(adj))
    edges = [(u, v) for u in vertices for v in indices(adj[u]) if u < v]
    for centers in range(1, full + 1):
        deg = [(row & centers).bit_count() for row in adj]
        inside = max(deg[u] for u in indices(centers))
        a = max((deg[x] for x in indices(full ^ centers)), default=0)
        cases = (a <= 1 and (inside == 0 or (d % 2 == 0 and inside == 1)),
                 a <= 2 and inside == 0,
                 a <= 3 and inside == 0 and d >= 4 and d % 2 == 0)
        if inside and not cases[0]:
            continue
        pairs = []
        for u, v in edges:
            if centers >> u & 1:
                pairs.append((u, v))
            elif centers >> v & 1:
                pairs.append((v, u))

        # Count conflicts via every original host edge, including exterior edges.
        closed = []
        for u, v in pairs:
            near = adj[u] | adj[v]
            closed.append(sum(1 << i for i, (x, y) in enumerate(pairs)
                              if near & ((1 << x) | (1 << y))))
        limits = (2*d - 1 if d % 2 else 3*d - 2, 5*d - 5, 8*d - 11)
        for i, eligible in enumerate(cases):
            if eligible:
                counts[i] += 1
                require(all(row.bit_count() <= limits[i] for row in closed),
                        (adj, centers, i))
        if cases[1] and d % 2:
            for row in closed:
                if row.bit_count() == limits[1]:
                    require(any(row & ~closed[i] for i in indices(row)), (pairs, row))
        if not inside and a:
            total, terminal = check_all_center_cliques(pairs, closed, deg, d, a)
            counts[4] += total
            counts[5] += terminal
        if cases[2] and not pairs:
            counts[3] += 1
    return counts


if __name__ == "__main__":
    totals = [0] * 6
    graphs = nx.graph_atlas_g()
    for graph in graphs:
        adjacency = [sum(1 << v for v in graph[u]) for u in range(len(graph))]
        clique_checks(adjacency)
        totals = [a+b for a, b in zip(totals, center_checks(adjacency))]
    require(len(graphs) == 1253, len(graphs))
    require(totals == [15370, 24261, 12456, 93, 1350538, 694273], totals)
    print(len(graphs), "graphs,", 6 * len(graphs), "clique inequalities")
    print("One, two and three degrees:", *totals[:3])
    print("Empty three-degree choices:", totals[3])
    print("All nonempty cliques and terminal cliques:", *totals[4:])
