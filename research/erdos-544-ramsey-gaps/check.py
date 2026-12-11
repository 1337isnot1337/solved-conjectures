"""Check the independence formulas directly. Requires Python 3 and NetworkX."""
from itertools import combinations

import networkx as nx


def subsets(s):
    for t in range(len(s) + 1):
        for a in combinations(sorted(s), t):
            yield set(a)


def independent(g):
    return [set(i) for i in nx.find_cliques(nx.complement(g))]


def check(g, u, example=False):
    """u is nonempty and independent. Build both variants from the original edges."""
    maximal = independent(g)
    k = max(map(len, maximal))
    n = {i: set(g[i]) for i in g}
    w = {x for x in g if len(n[x] & u) >= 2}
    outside = nx.induced_subgraph(g, set(g) - u)
    left = {i: ("L", i) for i in u}
    right = {i: ("R", i) for i in u}

    def build(blue=None):
        h = nx.Graph(outside)
        for i in u:
            h.add_nodes_from((left[i], right[i]))
            for x in n[i]:
                if blue is None or x not in blue:
                    h.add_edge(left[i], x)
                if blue is None or x not in w - blue:
                    h.add_edge(right[i], x)
            for j in u - {i}:
                if blue is not None or n[i].isdisjoint(n[j]):
                    h.add_edge(left[i], right[j])
        if blue is None or not blue:
            h.add_edges_from(("L0", r) for r in right.values())
        if blue is None or blue == w:
            h.add_edges_from(("R0", l) for l in left.values())
        if "L0" in h and "R0" in h:
            h.add_edge("L0", "R0")
        assert not any(nx.triangles(h).values())
        return max(map(len, independent(h)))

    def universal(s):
        return sum(all(n[i] & n[j] for j in (s & u) - {i}) for i in s & u)

    # A nonmaximal independent set can be optimal in this expression.
    all_sets = {frozenset(s) for a in maximal for s in subsets(a)}
    same = max(k + 1, max(len(s) + universal(s) for s in all_sets))
    assert build() == same

    def one_side(missing):
        if missing == w:
            best = max(len(s) + sum(n[i] & s <= w for i in u - s)
                       for s in maximal)
        else:
            best = max(len(s) + len(d) - len(s & set().union(*(n[i] for i in d))
                                             - missing)
                       for s in maximal for d in subsets(u - s))
        return best + (not missing)

    mixed = 2 + max(len(s - u) for s in maximal if s & u)
    success = []
    for blue in subsets(w):
        pred = max(mixed, one_side(blue), one_side(w - blue))
        got = build(blue)
        assert got == pred, (list(g.edges), list(g), u, w, blue, maximal, pred, got)
        if pred <= k + 1:
            success.append(sorted(blue))
    if example:
        print("n, k, U, W, symmetric alpha, good blue sets",
              len(g), k, sorted(u), sorted(w), same, success)
    return 1 << len(w)


if __name__ == "__main__":
    graphs = choices = colorings = 0
    for graph in nx.graph_atlas_g():
        if 1 <= len(graph) <= 6 and not any(nx.triangles(graph).values()):
            graphs += 1
            for anchors in subsets(set(graph)):
                if anchors and not graph.subgraph(anchors).number_of_edges():
                    choices += 1
                    colorings += check(graph, anchors)
    print(graphs, "graphs,", choices, "anchor sets,", colorings, "colorings")
    for graph in (nx.circulant_graph(8, [1, 4]), nx.petersen_graph(),
                  nx.circulant_graph(13, [1, 5])):
        check(graph, set(graph[0]), True)
