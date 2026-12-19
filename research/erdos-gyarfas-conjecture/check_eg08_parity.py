"""Exhaust all edge signings up to switching and all mark sets off one edge."""

from collections import Counter
from itertools import combinations
import sys

import networkx as nx


def bitsets(n):
    # Bit M encodes the subset whose characteristic vector is the integer M.
    size = 1 << n
    all_sets = (1 << size) - 1
    present = []
    for i in range(n):
        step = 1 << i
        absent = all_sets // ((1 << step) + 1)
        present.append((step, all_sets ^ absent))
    levels = [0] * (n + 1)
    for mask in range(size):
        levels[mask.bit_count()] |= 1 << mask
    return present, levels


def guaranteed(cycles, present, levels):
    """Smallest possible largest hit for each positive mark count."""
    down = 0
    for mask in cycles:
        down |= 1 << mask
    assert down
    for step, has in present:
        down |= (down & has) >> step
    # down is now the family of sets contained in at least one cycle.
    result = list(range(len(levels)))
    for missing in range(1, len(levels)):
        up = 0
        for step, has in present:
            up |= (down << step) & has
        if not (up & ~down):
            break
        for t, level in enumerate(levels):
            if level & up & ~down:
                result[t] = t - missing
        down |= up
    return result[1:]


def mark_guarantees(graph, edge, all_cycles, tables):
    """After deleting edge, switch labels to zero on a spanning tree."""
    host = graph.copy()
    host.remove_edge(*edge)
    tree = nx.minimum_spanning_tree(host)
    signs = {frozenset(e): 1 << i for i, e in enumerate(nx.difference(host, tree).edges)}
    marks = {v: 1 << i for i, v in enumerate(v for v in graph if v not in edge)}
    choices = set()
    for loop, edges in all_cycles:
        if frozenset(edge) not in edges:
            label = sum(signs.get(e, 0) for e in edges)
            choices.add((label, sum(marks.get(v, 0) for v in loop)))
    for negative in range(1 << len(signs)):
        balanced = [mask for label, mask in choices if (label & negative).bit_count() % 2 == 0]
        result = guaranteed(balanced, *tables)
        for t, hit in enumerate(result, 1):
            assert (100 * hit) ** 5 >= t ** 4
        yield result


def test_encoding():
    for n in range(1, 5):
        universe = range(1 << n)
        for first, second in combinations(universe, 2):
            direct = [min(max((mask & c).bit_count() for c in (first, second))
                          for mask in universe if mask.bit_count() == t) for t in range(1, n + 1)]
            assert guaranteed([first, second], *bitsets(n)) == direct


if __name__ == "__main__":
    test_encoding()
    counts = Counter()
    least = {}
    for line in sys.stdin.buffer:
        g = nx.from_graph6_bytes(line.strip())
        if nx.node_connectivity(g) < 3:
            continue
        assert set(dict(g.degree()).values()) == {3}
        n = len(g)
        data = bitsets(n - 2)
        least.setdefault(n, list(range(1, n - 1)))
        counts["graphs"] += 1
        loops = [(c, {frozenset(e) for e in nx.utils.pairwise(c, cyclic=True)})
                 for c in nx.simple_cycles(g)]
        for f in g.edges:
            counts["edges"] += 1
            for hits in mark_guarantees(g, f, loops, data):
                counts["signings"] += 1
                counts["cases"] += (1 << (n - 2)) - 1
                least[n] = list(map(min, least[n], hits))
    print(dict(counts))
    for order, hits in sorted(least.items()):
        print(order, hits)
