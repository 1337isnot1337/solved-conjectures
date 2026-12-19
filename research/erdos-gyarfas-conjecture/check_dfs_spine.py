"""Direct checks for DFS-SPINE.md and DFS-COMMON-PATH.md.

Run with Python 3.12 and NetworkX 3.7. The finite checks do not prove
the theorems or test the exponential threshold in Lyngsie–Merker.
"""

from collections import Counter
from itertools import combinations, product

import networkx as nx


def local_gap(a, b):
    """After removing the common prefix and suffix, test disjoint interiors."""
    if abs(len(a) - len(b)) not in (1, 2):
        return False
    start = next(i for i, (u, v) in enumerate(zip(a, b)) if u != v)
    end = next(i for i, (u, v) in enumerate(zip(reversed(a), reversed(b))) if u != v)
    return set(a[start:len(a) - end]).isdisjoint(b[start:len(b) - end])


def admissible_pairs(d):
    """Enumerate paths directly, without cycle or gate selection."""
    j = nx.Graph()
    j.add_nodes_from(d)
    for a, b in combinations(d, 2):
        seen = []
        for path in nx.all_simple_paths(d, a, b):
            if any(local_gap(path, other) for other in seen):
                j.add_edge(a, b)
                break
            seen.append(path)
    return j


def parity_class(d):
    if d.size() == len(d):
        cycle, = nx.cycle_basis(d)
        if len(cycle) % 4 == 2:
            forest = d.copy()
            forest.remove_edges_from(nx.utils.pairwise(cycle, cyclic=True))
            return set().union(*(nx.node_connected_component(forest, v) for v in cycle[::2]))
    return None


def check_marks(d, counts):
    j = admissible_pairs(d)
    red = parity_class(d)
    required = frozenset(v for v in d if d.degree(v) < 3)
    optional = set(d) - required
    pieces = []
    for v in nx.articulation_points(d):
        pieces.extend(nx.connected_components(d.subgraph(set(d) - {v})))
    for size in range(len(optional) + 1):
        for extra in combinations(optional, size):
            m = required.union(extra)
            if len(m) < 2 or any(m.isdisjoint(c) for c in pieces):
                continue
            expected = {m} if red is None else {m & red, m - red}
            actual = {frozenset(t) for t in nx.connected_components(j.subgraph(m))}
            assert expected == actual, (list(d.edges()), m, expected, actual)
            counts[len(d), len(expected)] += 1


def marked_examples():
    # Trees at alternating positions, then two cyclic regions joined
    # at one or more positions. Include a shared contact and a square.
    for size in [6, 10, 14]:
        d = nx.cycle_graph(size)
        d.add_edges_from([(0, size), (size, size + 1), (size, size + 2)])
        yield d
    for ends in [(0, 0, 0), (0, 2, 4), (0, 0, 4), (0, 4, 8)]:
        d = nx.disjoint_union(nx.cycle_graph(10), nx.cycle_graph(6))
        d.add_edges_from(zip(ends, (10, 12, 14)))
        yield d


def exterior(word, circular):
    """A path or a cycle of sites, with one private port leaf at each."""
    n = len(word)
    k = nx.cycle_graph(n) if circular else nx.path_graph(n)
    k.add_edges_from((v, n + v) for v in range(n))
    cycles = [[n + v for v, i in enumerate(word) if i == c] for c in sorted(set(word))]
    g = k.copy()
    for ports in cycles:
        nx.add_cycle(g, ports)
    assert nx.is_biconnected(g) and max(dict(g.degree()).values()) <= 3
    return g, k, cycles


def choices(ports):
    for i, j in combinations(range(len(ports)), 2):
        if abs(len(ports) - 2 * (j - i)) in (1, 2, 4):
            yield ports[i:j + 1], (ports[j:] + ports[:i + 1])[::-1]


def check_chain(count):
    # The spanning intervals of the groups intersect exactly at consecutive
    # indices. Choose separated groups and expand every binary alternative.
    word = [0]
    for i in range(2 * count):
        word.extend((i, i + 1, i))
    word.extend((2 * count, 2 * count))
    g, _, cycles = exterior(word, False)
    n = len(word)
    intervals = [(c[0] - n, c[-1] - n) for c in cycles]
    for i, j in combinations(range(len(cycles)), 2):
        assert (intervals[i][1] >= intervals[j][0]) == (j == i + 1)
    options = []
    for c in cycles[1::2]:
        options.append(next(pair for pair in choices(c) if pair[0] == c))
    lengths = Counter()
    for selected in product(*options):
        path = [cycles[0][0]]
        start = 0
        for arc in selected:
            path.extend(range(start, arc[0] - n + 1))
            path.extend(arc)
            start = arc[-1] - n
        path.extend(range(start, n))
        path.append(cycles[-1][-1])
        assert nx.is_simple_path(g, path)
        lengths[len(path) - 1] += 1
    assert max(lengths) - min(lengths) == count and len(lengths) == count + 1
    return sum(lengths.values())


def check_layer(circular):
    # One central group and three children, traversing either common
    # bridges or a common nontrivial block. Test every allowed choice.
    word = [0] + [1] * 5 + [2] * 6 + [0] + [3] * 10 + [0]
    _, k, cycles = exterior(word, circular)
    nx.add_cycle(k, cycles[0])
    tests = 0
    for pairs in product(*(choices(c) for c in cycles[1:])):
        h = k.copy()
        special = [(a[0], a[-1]) for a, _ in pairs]
        h.add_edges_from(special)
        block = next(c for c in nx.biconnected_components(h) if set(cycles[0]) <= c)
        assert all({u, v} <= block for u, v in special)
        assert all(block.isdisjoint(arc[1:-1]) for pair in pairs for arc in pair)
        tests += 1
    return tests


if __name__ == "__main__":
    atlas = Counter()
    for graph in nx.graph_atlas_g():
        if len(graph) >= 3 and graph.size() >= len(graph) and nx.is_connected(graph):
            check_marks(graph, atlas)
    print("Atlas by (order, components)", sorted(atlas.items()), "total", sum(atlas.values()))
    extra = Counter()
    for graph in marked_examples():
        check_marks(graph, extra)
    print("Additional marked cases", sum(extra.values()))
    print("Chain paths", check_chain(10))
    print("Common block selections", check_layer(False), check_layer(True))
