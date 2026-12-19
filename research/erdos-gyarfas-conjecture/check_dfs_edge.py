"""Check the two cubic reductions of DFS-MARKED-EDGES.md on graph6 inputs.

Use a stream of connected simple cubic graphs, one per line. Example:
    nauty-geng -cq -d3 -D3 10 | python3 check_dfs_edge.py
"""

from collections import Counter
from itertools import combinations
import sys

import networkx as nx


def key(u, v):
    return min(u, v), max(u, v)


def cycle_masks(g):
    # One bit per original edge, so the cycle tests work for all edge weights.
    for cycle in nx.simple_cycles(g):
        yield sum(g[u][v]["mask"] for u, v in nx.utils.pairwise(cycle, cyclic=True))


def shores(g):
    """List both sides of every nontrivial three-edge cut."""
    out = []
    nodes = set(g)
    root = min(nodes)
    for size in range(3, len(g) - 2, 2):
        for group in combinations(nodes - {root}, size):
            side = set(group)
            crossing = {key(u, v) for u in side for v in g[u] if v not in side}
            if len(crossing) == 3:
                out.extend([(side, crossing), (nodes - side, crossing)])
    return out


def check_smaller(g, h, masks, counts, kind, lost=0):
    assert len(h) == len(g) - 2 and all(d == 3 for _, d in h.degree())
    assert nx.edge_connectivity(h) == 3
    total = sum(data["mask"] for _, _, data in h.edges(data=True))
    assert total + lost == (1 << g.size()) - 1
    smaller = set(cycle_masks(h))
    assert smaller <= masks, (list(g.edges()), list(h.edges()), smaller - masks)
    counts[kind] += 1
    counts[kind + " lifts"] += len(smaller)


def check(g, counts):
    assert all(d == 3 for _, d in g.degree()) and not nx.number_of_selfloops(g)
    if nx.edge_connectivity(g) < 3:
        return
    counts["graphs"] += 1
    if len(g) <= 4:
        return
    for i, (u, v) in enumerate(g.edges()):
        g[u][v]["mask"] = 1 << i
    masks = set(cycle_masks(g))
    sides = shores(g)
    protected = set().union(*(crossing for _, crossing in sides))
    free = nx.Graph()
    free.add_nodes_from(g)
    for u, v in g.edges():
        if key(u, v) in protected:
            continue
        free.add_edge(u, v)
        h = g.copy()
        h.remove_edge(u, v)
        for p in (u, v):
            a, b = h[p]
            assert not h.has_edge(a, b)
            h.add_edge(a, b, mask=h[p][a]["mask"] | h[p][b]["mask"])
            h.remove_node(p)
        check_smaller(g, h, masks, counts, "smooth", g[u][v]["mask"])

    found = False
    for (left, dl), (right, dr) in combinations(sides, 2):
        middle = set(g) - left - right
        if not left.isdisjoint(right) or len(middle) != 2 or len(dl & dr) != 1:
            continue
        u, v = middle
        if not g.has_edge(u, v):
            continue
        a, b = next(iter(dl & dr))
        lu, = left & set(g[u])
        lv, = left & set(g[v])
        ru, = right & set(g[u])
        rv, = right & set(g[v])
        h = g.copy()
        h.remove_nodes_from(middle)
        h[a][b]["mask"] |= g[u][v]["mask"]
        h.add_edge(lu, rv, mask=g[lu][u]["mask"] | g[v][rv]["mask"])
        h.add_edge(lv, ru, mask=g[lv][v]["mask"] | g[u][ru]["mask"])
        check_smaller(g, h, masks, counts, "transpose")
        found = True
    if not found:
        counts["without transpose"] += 1
        assert 4 * sum(d >= 2 for _, d in free.degree()) >= len(g)


if __name__ == "__main__":
    checked = Counter()
    for graph6 in sys.stdin.buffer:
        check(nx.from_graph6_bytes(graph6.strip()), checked)
    assert checked["graphs"]
    print(dict(sorted(checked.items())))
