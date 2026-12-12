"""Local checks for EG19-TERMINAL-TRIANGLES.md.

Uses Yuta110972's graph6 input from Zenodo 24267487. The weighted checks
adapt eg10's two-boundary reduction. Only integer and rational arithmetic
is used on finite values.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import inf
from pathlib import Path
import sys
from zipfile import ZipFile

import networkx as nx

L = F(167, 100)
THETA = F(59, 50)
GENERAL = F(4, 25)
PENT = F(137, 1000)
PARENT, CLOSURE = 1, 2
DATA = "S32_SUPPLEMENT_V1/data/clusters/clusters_S32.g6"


@cache
def w(depth):
    return L ** (-depth)


def profiles(path):
    counts = Counter()
    maxima = {}
    for line in Path(path).read_text().splitlines():
        kind, *row = line.split()
        assert kind in {"A", "P"} and len(row) == 8
        *hist, num = map(int, row)
        assert min(hist) >= 0 and num > 0
        total = sum(h * (w(i // 2) + w((i - 1) // 2)) for i, h in enumerate(hist, 17))
        counts[kind] += num
        maxima[kind] = max(maxima.get(kind, (0, [])), (total, hist))
    print("Closure visits", counts)
    for kind, bound in (("A", GENERAL), ("P", PENT)):
        cost, hist = maxima[kind]
        print("Maximum", kind, cost, hist)
        assert 0 < cost < bound


def clusters(path):
    with ZipFile(path) as archive:
        data = archive.read(DATA)
    assert sha256(data).hexdigest() == "55e2b1e694afb993887aab19c0f9448d267cab3f7d2bc7294373ac08bdef6f31"
    return [nx.from_graph6_bytes(row) for row in data.splitlines()]


def allowed(length):
    return 17 <= length <= 21 or 33 <= length <= 42 or 65 <= length <= 85


def exits(g):
    ports = [x for x in g if g.degree(x) == 2]
    for x, y in combinations(ports, 2):
        lengths = {len(p) - 1 for p in nx.all_simple_paths(g, x, y)}
        for m in range(1, 22):
            if all(allowed(m + d) for d in lengths):
                yield x, y, m


# Entries store lower envelopes of pairs. For fixed heights and forest
# flags a pair gives the best connected and best separated scores.
def insert(tab, key, a, b):
    points = tab[key]
    if any(x <= a and y <= b for x, y in points):
        return
    points[:] = [(x, y) for x, y in points if x < a or y < b]
    points.append((a, b))


def edge():
    table = defaultdict(list)
    for h in (-1, 0, 1):
        value = 1 + w(h)
        if h:
            insert(table, (h, int(h < 0), int(h > 0)), 0, -inf)
        insert(table, (h, CLOSURE, CLOSURE), (THETA - 1) * value, -value)
    return table


def pentagon():
    # Boundary is 0,2 in cyclic order 0,1,2,3,4. External incidence is
    # the default parent choice if neither rim neighbor is lower.
    table = defaultdict(list)
    for steps in product((-1, 0, 1), repeat=4):
        h = [0]
        for step in steps:
            h.append(h[-1] + step)
        if abs(h[4]) > 1:
            continue
        weights = [w(i) for i in h]
        edges = [weights[i] + weights[(i + 1) % 5] for i in range(5)]
        choices = []
        for i in range(5):
            lower = []
            if h[i - 1] < h[i]:
                lower.append((i - 1) % 5)
            if h[(i + 1) % 5] < h[i]:
                lower.append(i)
            choices.append(lower or [-1])
        scores = []
        for parents in product(*choices):
            unused = set(range(5)) - set(parents)
            if len(unused) == 1:
                charge = PENT * max(weights)
            else:
                charge = GENERAL * sum(weights[i] for i in range(5)
                                       if i not in unused and (i - 1) % 5 not in unused)
            initial = (2 - L) * sum(weights) + (THETA - 1) * sum(edges[i] for i in unused)
            connected = initial - THETA * (min(edges[i] for i in unused) + charge)
            first = min((edges[i] for i in unused if i < 2), default=inf)
            second = min((edges[i] for i in unused if i >= 2), default=inf)
            separated = connected - THETA * max(first, second)
            scores.append((connected, separated, parents))
        # Choose BFS ties on the pentagon before the rest of the tree.
        a, b, parents = max(scores)
        assert a >= 0

        def flag(i):
            unused = set(range(5)) - set(parents)
            return int(parents[i] >= 0) | CLOSURE * int(i in unused or (i - 1) % 5 in unused)

        insert(table, (h[2], flag(0), flag(2)), a, b)
    return table


def reverse(table):
    return {(-h, v, u): [(a * w(-h), b * w(-h)) for a, b in points]
            for (h, u, v), points in table.items()}


def combine(left, right, score=None):
    table = defaultdict(list)
    for (h, u, v), ps in left.items():
        for (k, r, s), qs in right.items():
            if score is None:  # parallel
                if h != k or u & r & PARENT or v & s & PARENT:
                    continue
                for (a, b), (e, f) in product(ps, qs):
                    best = max(a + f, b + e)
                    if best != -inf:
                        insert(table, (h, u | r, v | s), best, b + f)
            else:  # series
                if v & r & PARENT:
                    continue
                extra = score(v | r)
                if extra == -inf:
                    continue
                for (a, b), (e, f) in product(ps, qs):
                    best = a + w(h) * (extra + e)
                    sep = max(b + w(h) * (extra + e), a + w(h) * (extra + f))
                    insert(table, (h + k, u, s), best, sep)
    return table


def minimum(g, apices, joint):
    def score(u, flags):
        if g.degree(u) == 3 and not flags & PARENT:
            return -inf
        if joint and u in range(5):
            return 0
        charge = GENERAL if u in apices and not flags & CLOSURE else 0
        return 2 - L - THETA * charge

    nodes = set(g)
    net = defaultdict(dict)

    def add(u, v, tab):
        if v in net[u]:
            tab = combine(net[u][v], tab)
        net[u][v] = tab
        net[v][u] = reverse(tab)

    if joint:
        assert all(g.has_edge(i, (i + 1) % 5) for i in range(5))
        assert [g.degree(i) for i in range(5)] == [3, 2, 3, 2, 2]
        nodes -= {1, 3, 4}
        add(0, 2, pentagon())
    for u, v in g.edges:
        if u in nodes and v in nodes:
            add(u, v, edge())

    while len(nodes) > 2:
        degree, u = min((len(net[x]), x) for x in nodes)
        assert degree == 2
        a, b = net[u]
        tab = combine(net[a][u], net[u][b], lambda flags: score(u, flags))
        del net[a][u], net[b][u], net[u]
        nodes.remove(u)
        add(a, b, tab)

    a, b = nodes
    return min(x + score(a, u) + w(h) * score(b, v)
               for (h, u, v), pts in net[a][b].items()
               if min(score(a, u), score(b, v)) > -inf
               for x, _ in pts)


def check_clusters(graphs):
    assert len(graphs) == 46 and 2 - L > THETA * GENERAL
    pentagon()  # also checks the isolated pentagon
    minima = {}
    for i, g in enumerate(graphs, 1):
        assert len(g) <= 27 and 5 * (g.number_of_edges() + 1 - len(g)) <= len(g)
        if i == 1:
            assert nx.is_isomorphic(g, nx.cycle_graph(5))
            continue
        if i == 7:
            assert set(exits(g)) == {(2, 5, 14), (9, 12, 14)}
            assert nx.diameter(g) == 5
            minima[i] = min(minimum(g, pair, False) for pair in combinations(g, 2))
        elif i >= 13:
            assert not list(exits(g))
            minima[i] = minimum(g, set(), False)
        else:
            minima[i] = minimum(g, set(g), i in (4, 10, 11, 12))
        assert minima[i] >= 0, (i, minima[i])
    print("46 cluster checks passed, including", len(graphs[6]) * (len(graphs[6]) - 1) // 2,
          "apex pairs tested for cluster 7")


AA = {1, 3, 7, 8, 9, *range(15, 20)}
AB = {3, 7, 8, *range(15, 20)}
BB = {2, 6, 7, *range(14, 19)}
PERMITTED = (AA, AB, BB | AB)


def merge(left, right):
    # Each side stores occupied (level, type) pairs and the levels with
    # exactly one B still available for a forced pairing.
    p, free_p = left
    q, free_q = right
    for i, a in p:
        for j, b in q:
            d = i + j
            if d not in PERMITTED[a + b]:
                return
            if a == b == 1 and d not in BB:
                if i not in free_p or j not in free_q:
                    return
                free_p = free_p - {i}
                free_q = free_q - {j}
    duplicate = {i for i, a in p & q if a}
    return p | q, (free_p | free_q) - duplicate


@cache
def rooted(height, root=False):
    # Numerator of total weight at denominator 167**height.
    empty = (frozenset(), frozenset())
    if height < 0:
        return {empty: 0}
    children = {}
    for (points, free), value in rooted(height - 1).items():
        state = frozenset((i + 1, a) for i, a in points), frozenset(i + 1 for i in free)
        children[state] = 100 * value
    result = {}
    for kind in ((0, 1) if root else (-1, 0, 1)):
        if kind == -1:
            table = {empty: 0}
        else:
            key = frozenset({(0, kind)}), frozenset({0} if kind else ())
            table = {key: 167**height}
        for _ in range(2 + int(root) - int(kind >= 0)):
            fresh = {}
            for key, value in table.items():
                for child, extra in children.items():
                    state = merge(key, child)
                    if state is not None and value + extra > fresh.get(state, -1):
                        fresh[state] = value + extra
            table = fresh
        result.update(table)
    return result


def terminals():
    for extra in range(3):
        lengths = {d for d in range(29)
                   if all(not 2 * d + 3 + extra <= 2**k <= 3 * d + 4 + 2 * extra
                          for k in range(2, 7))}
        assert lengths == (AA, AB, BB)[extra]
    assert AB - BB == {3, 8, 19}
    assert [{h for h in range(1, 15) if 2*h in s} for s in PERMITTED] == [
        {4, 8, 9}, {4, 8, 9}, {1, 3, 4, 7, 8, 9}]
    scores = rooted(9, True)
    for kind in (0, 1):
        best = max(v for (points, _), v in scores.items() if (0, kind) in points)
        print("Root", "AB"[kind], F(best, 167**9))
        assert F(best, 167**9) == 1 + (4 * w(3) if not kind else 2 * w(2))
    assert 2 * w(2) < 4 * w(3)
    coefficient = L - 4 * w(3)
    assert coefficient / (2 * w(14)) > 532
    aggregate = sum(m * w(i) for i, m in enumerate(
        [1, 2, 2, 4, 5, 5, 5, 8, 16, 32, 32, 32, 32, 32]))
    tail = sum(F(4, 2**j-2) for j in range(5, 11)) + F(8, 2**11-2)
    deficit = 1 - 2 * (F(1, 5) + tail)
    assert deficit > F(77, 1000) > F(32, 533)
    assert 0 < coefficient < aggregate
    assert 0 < 77 * aggregate + 10 * coefficient < 34000 * (coefficient * deficit - 64 * w(14))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    profiles(sys.argv[1])
    terminals()
    check_clusters(clusters(sys.argv[2]))
