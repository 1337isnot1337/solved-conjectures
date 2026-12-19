"""Finite checks for EG17-PATH-GAPS.md. Requires NetworkX for graph_atlas_g."""

from itertools import combinations, permutations, product

import networkx as nx


def switches():
    """Replace gaps in the word by chords and test the actual 2-regular graph."""
    def cycles(word):
        graph = nx.MultiGraph()
        for name in set(word):
            i, j = [i for i, u in enumerate(word) if u == name]
            graph.add_edge(i, j)
        for i in range(1, len(word), 2):
            graph.add_edge(i, (i + 1) % len(word))
        assert all(d == 2 for _, d in graph.degree())
        return nx.number_connected_components(graph)

    assert cycles("abab") == 1 and cycles("abba") == 2
    assert cycles("abcdbadc") == 1
    for p in permutations(range(5)):
        assert any(i < j < k or i > j > k for i, j, k in combinations(p, 3))
    count = 0
    for left, right in product(combinations(range(6), 3), repeat=2):
        for lengths in product(range(1, 5), repeat=3):
            def delta(i, j):
                return (lengths[i] + lengths[j] - abs(left[j] - left[i])
                        - abs(right[j] - right[i]))

            assert delta(0, 1) + delta(1, 2) - delta(0, 2) == 2 * lengths[1]
            count += 1
    for sizes in product((1, 2), repeat=5):
        assert any(sizes[i] + sizes[j] + j - i in (4, 8)
                   for i, j in combinations(range(5), 2))
    return count


def diagonals(n):
    """Enumerate noncrossing subsets, allowing both side chains to be empty."""
    possible = [(i, j) for i in range(n) for j in range(i + 2, n)
                if (i, j) != (0, n - 1)]

    def extend(chosen, later):
        assert set(range(1, n - 1)) - {i for edge in chosen for i in edge}
        total = 1
        for k, (a, b) in enumerate(later):
            available = [(u, v) for u, v in later[k + 1:]
                         if not (a < u < b < v or u < a < v < b)]
            total += extend(chosen + [(a, b)], available)
        return total

    return extend([], possible)


def interiors():
    """Test the lemma allowing squares involving z and a near foot."""
    count = good = extra = 0
    for graph in nx.graph_atlas_g():
        n = len(graph)
        if not 1 <= n <= 6 or not nx.is_connected(graph):
            continue
        vertices = frozenset(graph)
        pairs = list(combinations(vertices, 2))
        common = {p: set(graph[p[0]]) & set(graph[p[1]]) for p in pairs}
        if any(len(c) > 1 for c in common.values()):
            continue
        subsets = [frozenset(v) for k in range(1, n + 1)
                   for v in combinations(vertices, k)]
        possible = [s for s in subsets
                    if not any(common[i, j] for i, j in combinations(sorted(s), 2))]
        needs = [(s, 3 - len(set().union(*(graph[i] for i in s)) - s))
                 for s in subsets]
        needs = [(s, k) for s, k in needs if k > 0]
        paths = {(i, j): list(nx.all_simple_paths(graph, i, j))
                 for i in vertices for j in vertices if i != j}
        for a, b in combinations(possible, 2):
            # Any overlap gives a passage of length two.
            if a & b:
                continue
            routes = [path for i in a for j in b for path in paths[i, j]]
            if len({len(q) for q in routes}) > 1:
                continue
            for z in possible:
                count += 1
                if any(sum(bool(t & s) for t in (a, b, z)) < k
                       for s, k in needs):
                    continue
                good += 1
                extra += int(len(a & z) >= 2 or len(b & z) >= 2)
                assert all(len(q) == 2 and set(q) <= z for q in routes)
    return count, good, extra


if __name__ == "__main__":
    print("delta triples", switches())
    print("noncrossing families", sum(diagonals(n) for n in range(4, 11)))
    print("interiors (tested, satisfying, extra squares)", interiors())
