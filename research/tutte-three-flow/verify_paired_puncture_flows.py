"""Check the two-puncture switching identity and the two rooted alternatives."""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product


@lru_cache(maxsize=None)
def flows(n, edges):
    """Enumerate the ternary cycle space by independently choosing chord values."""
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    parents = {}
    order = []
    for root in range(n):
        if root in parents:
            continue
        parents[root] = None
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v, i in adj[u]:
                if v not in parents:
                    parents[v] = (u, i)
                    order.append(v)
                    queue.append(v)
    tree = {parents[v][1] for v in order}
    chords = [i for i in range(len(edges)) if i not in tree]
    rows = []
    for values in product(range(3), repeat=len(chords)):
        x = [0] * len(edges)
        div = [0] * n
        for i, a in zip(chords, values):
            u, v = edges[i]
            x[i] = a
            div[u] += a
            div[v] -= a
        for v in reversed(order):
            u, i = parents[v]
            x[i] = (-div[v] if edges[i][0] == v else div[v]) % 3
            div[u] += div[v]
        assert all(div[v] % 3 == 0 for v, parent in parents.items() if parent is None)
        rows.append((tuple(x), sum(1 << i for i, val in enumerate(x) if val)))
    return rows


def has_full(n, edges):
    full = (1 << len(edges)) - 1
    return any(s == full for _, s in flows(n, edges))


def cuts(n, edges):
    for s in range(1, (1 << n) - 1):
        yield s, sum(1 << i for i, (u, v) in enumerate(edges)
                     if ((s >> u) ^ (s >> v)) & 1)


def is_connected(n, edges, vertices):
    reached = vertices & -vertices
    while True:
        added = reached
        for u, v in edges:
            pair = (1 << u) | (1 << v)
            if pair & reached and not pair & ~vertices:
                added |= pair
        if reached == added:
            return reached == vertices
        reached = added


def graph_cycles(n, edges):
    for mask in range(1, 1 << len(edges)):
        selected = [edge for i, edge in enumerate(edges) if mask & (1 << i)]
        degree = Counter(v for edge in selected for v in edge)
        verts = sum(1 << v for v in degree)
        if all(d == 2 for d in degree.values()) and is_connected(n, selected, verts):
            yield mask


def compress(edges):
    # Labels may be shared by two marked sockets.
    sites = sorted({v for edge in edges for v in edge})
    labels = {v: i for i, v in enumerate(sites)}
    return len(sites), tuple((labels[u], labels[v]) for u, v in edges)


def contract(edges, index):
    a, b = edges[index]
    reduced = []
    for u, v in edges:
        u = a if u == b else u
        v = a if v == b else v
        if u != v:
            reduced.append((u, v))
    return compress(reduced)


@lru_cache(maxsize=None)
def check_closure(n, edges, block, e, g, forced_ratio, series):
    a, b = edges[e]
    c, d = edges[g]
    if forced_ratio == 1:  # The forbidden target is negative.
        c, d = d, c
    pieces = [edge for i, edge in enumerate(edges) if block & (1 << i) and i not in (e, g)]
    pieces.extend([(a, n), (c, n), (b, n + 1), (d, n + 1), (n, n + 1)])
    size, closure = compress(pieces)
    assert not has_full(size, closure)
    assert has_full(*contract(closure, len(closure) - 1))
    minimum_width = min(mask.bit_count() for _, mask in cuts(size, closure))
    assert (minimum_width == 1) == series
    if series:
        return
    while True:
        smaller = None
        for i in range(len(closure) - 1):
            candidate = contract(closure, i)
            if not has_full(*candidate):
                smaller = candidate
                break
        if smaller is None:
            break
        size, closure = smaller
        assert has_full(*contract(closure, len(closure) - 1))
    assert min(mask.bit_count() for _, mask in cuts(size, closure)) >= 3
    assert all(has_full(*contract(closure, i)) for i in range(len(closure)))


def check_graph(n, edges):
    rows = flows(n, edges)
    full = (1 << len(edges)) - 1
    support = {}
    for val, mask in rows:
        support.setdefault(mask, []).append(val)
    counts = Counter()
    for h, red in rows:
        for k, blue in rows:
            if red | blue != full:
                continue
            z = red & blue
            neg = sum(1 << i for i in range(len(edges))
                      if z & (1 << i) and h[i] != k[i])
            counts[neg, z ^ neg] += 1
    expected = {(full ^ a, full ^ b): len(ra) * len(rb)
                for a, ra in support.items() for b, rb in support.items() if a | b == full}
    assert counts == expected
    totals = Counter(identity_rows=sum(counts.values()))
    if full in support:
        return totals
    all_cycles = list(graph_cycles(n, edges))
    all_vertices = (1 << n) - 1
    bonds = [(s, w) for s, w in cuts(n, edges)
             if is_connected(n, edges, s) and is_connected(n, edges, all_vertices ^ s)]
    for e, g in combinations(range(len(edges)), 2):
        marks = (1 << e) | (1 << g)
        for fe in support.get(full ^ (1 << e), []):
            for fg in support.get(full ^ (1 << g), []):
                both = [tuple((x + sign * y) % 3 for x, y in zip(fe, fg)) for sign in (1, -1)]
                colors = [sum(1 << i for i, val in enumerate(z) if val) for z in both]
                ratios = []
                choices = []
                for vals, color in zip(both, colors):
                    cycles = [m for m in all_cycles if m & ~color == 0 and m & (1 << e)]
                    block = 0
                    for m in cycles:
                        block |= m
                    assert any(m & marks == marks for m in cycles)
                    ratio = vals[e] * vals[g] % 3
                    assert {x[e] * x[g] % 3 for x in support[block]} == {ratio}
                    ratios.append(ratio)
                    series = all(m & (1 << g) for m in cycles)
                    check_closure(n, edges, block, e, g, ratio, series)
                    choices.append([s for s, cut in bonds if cut & color == marks] if series else [])
                    assert bool(choices[-1]) == series
                assert set(ratios) == {1, 2}
                totals['private_pairs'] += 1
                sides = sum(bool(side) for side in choices)
                totals[f'{sides}_series'] += 1
                if sides == 2:
                    endpoints = edges[e] + edges[g]
                    assert len(set(endpoints)) == 4
                    s, t = choices[0][0], choices[1][0]
                    assert len({((s >> v) & 1, (t >> v) & 1) for v in endpoints}) == 4
                    ds = next(m for shore, m in bonds if shore == s)
                    dt = next(m for shore, m in bonds if shore == t)
                    assert ds & dt == marks
    return totals


def check_positive_repair():
    # Two vertex-disjoint triangles share one edge each with the physical square.
    edges = ((0, 1), (2, 3), (1, 4), (4, 0), (3, 5), (5, 2), (1, 2), (3, 0))
    rows = {x for x, _ in flows(6, edges)}
    square = (1, 1, 0, 0, 0, 0, 1, 1)
    assert square in rows
    zeros = set()
    for a, b in product((1, 2), repeat=2):
        triangles = (a, b, a, a, b, b, 0, 0)
        assert triangles in rows
        first = tuple(2 * (h + k) % 3 for h, k in zip(triangles, square))
        second = tuple(2 * (h - k) % 3 for h, k in zip(triangles, square))
        assert first in rows and second in rows
        left = frozenset(i for i, val in enumerate(first) if not val)
        right = frozenset(i for i, val in enumerate(second) if not val)
        assert right == {0, 1} - left
        zeros.add(left)
    assert zeros == {frozenset(), frozenset({0}), frozenset({1}), frozenset({0, 1})}


if __name__ == "__main__":
    wheel = tuple((i, (i + 1) % 5) for i in range(5)) + tuple((i, 5) for i in range(5))
    prism = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5))
    graphs = [(4, tuple(combinations(range(4), 2))), (6, wheel), (6, prism),
              (6, tuple((u, v) for u in range(3) for v in range(3, 6)))]
    total = Counter()
    for sites, graph in graphs:
        total.update(check_graph(sites, graph))
    assert all(total[f'{n}_series'] > 0 for n in range(3))
    print(f"{len(graphs)} graphs, {total['identity_rows']} ordered switching pairs, "
          f"{total['private_pairs']} pairs of private witnesses")
    print("Pairs with zero, one and two series explanations:",
          *(total[f'{n}_series'] for n in range(3)))
    check_positive_repair()
    print("The triangle-and-square control realizes all four redistributions of the two zeros.")
