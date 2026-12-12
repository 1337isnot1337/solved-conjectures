"""Small independent checks for the equal-length lemma and the strip examples."""

from itertools import combinations, product

import networkx as nx


def subsets(nodes):
    for size in range(1, len(nodes) + 1):
        yield from map(frozenset, combinations(nodes, size))


def square_free(graph):
    return all(len(set(graph[x]).intersection(graph[y])) < 2
               for x, y in combinations(graph, 2))


def equal_ears():
    """Test all square-free connected atlas interiors with up to seven vertices."""
    interiors = cases = accepted = 0
    for w in nx.graph_atlas_g():
        if not w or not nx.is_connected(w) or not square_free(w):
            continue
        interiors += 1
        n = len(w)
        sets = list(subsets(w))
        feet = [a for a in sets if all(len(a.intersection(w[v])) <= 1 for v in w)]
        pairs = []
        for a, b in combinations(feet, 2):
            if a & b:
                continue
            paths = (path for x in a for y in b for path in nx.all_simple_paths(w, x, y))
            if len({len(path) for path in paths}) == 1:
                pairs.append((a, b))
        choices = [(f,) for f in feet] + pairs
        for a, b in product(pairs, choices):
            ports = a + b
            if any(len(x & y) > 1 for x, y in combinations(ports, 2)):
                continue
            cases += 1
            if any(len(nx.node_boundary(w, s)) + sum(bool(x & s) for x in ports) < 3
                   for s in sets):
                continue
            accepted += 1
            assert n == 2 and all(sum(v in x for x in group) == 1
                                  for v in w for group in (a, b)), (w.edges, a, b)
    print("interiors, attachments tested, accepted", interiors, cases, accepted)
    assert accepted


def coordinates(s):
    q = 8
    sites = [0]
    for j in range(1, s + 1):
        n = 1 << j
        sites = [x + 3 * e * q for e in range(n) for x in sites]
        q *= 16 * n
    return sites


def strip(xs, split):
    """Retain all columns. A weighted edge represents the internal degree-two sites."""
    g = nx.Graph()
    for i, x in enumerate(xs):
        column = [(i, k) for k in range(3 + split)]
        nx.add_path(g, column, weight=1)
        if i:
            for k, end in [(0, 0), (1 + split, 1), (2 + split, 2 + split)]:
                length = x - xs[i - 1] - int(end == 1 and split)
                g.add_edge((i - 1, k), (i, end), weight=length)
    return g


def check_strips():
    checks = cycles = 0
    for s in range(1, 5):
        xs = coordinates(s)
        assert len(xs) == len(set(xs)) == 1 << (s * (s + 1) // 2)
        for i, j in combinations(range(len(xs)), 2):
            gap = 2 * (xs[j] - xs[i])
            lower = gap - (j - i)
            upper = gap + 3 * (j - i + 1)
            assert lower > 0 and (lower - 1).bit_length() == upper.bit_length()
            checks += 1
        if s <= 2:
            for split in (False, True):
                g = strip(xs, split)
                if split:
                    assert max(dict(g.degree()).values()) == 3
                for cycle in nx.simple_cycles(g):
                    length = nx.path_weight(g, cycle + [cycle[0]], "weight")
                    assert length & (length - 1), (s, split, cycle, length)
                    cycles += 1
    print("column intervals, explicit simple cycles", checks, cycles)


if __name__ == "__main__":
    equal_ears()
    check_strips()
