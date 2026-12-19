"""Check DFS-COMMON-CYCLE.md reductions on small graph6 inputs.

Each dictionary key encodes the original edges on a retained wire as a
bit mask. Enumerate actual cycles on both ends of the reduction and test
all requested switches at once. Use Python 3.12 and NetworkX 3.7.
"""

from collections import Counter, defaultdict
from itertools import combinations
import sys

import networkx as nx


def vertices(edges):
    return {u for pair in edges.values() for u in pair}


def star(edges, v):
    return [m for m, ends in edges.items() if v in ends]


def other(edges, m, u):
    a, b = edges[m]
    assert u in (a, b)
    return a if b == u else b


def cuts(edges):
    """Exhaustive 3-edge-connectivity check. Return oriented proper 3-cuts."""
    vs = vertices(edges)
    bits = {v: 0 for v in vs}
    for i, (x, y) in enumerate(edges.values()):
        assert x != y
        bits[x] |= 1 << i
        bits[y] |= 1 << i
    out = {}
    root = min(vs)
    for k in range(1, len(vs)):
        for group in combinations(vs - {root}, k):
            mask = 0
            for u in group:
                mask ^= bits[u]
            assert mask.bit_count() >= 3
            if mask.bit_count() == 3 and 1 < k < len(vs) - 1:
                crossing = {m for i, m in enumerate(edges) if mask >> i & 1}
                out[frozenset(group)] = out[frozenset(vs - set(group))] = crossing
    return out


def simplify(edges, hubs, f, counts):
    hidden = 0
    while True:
        sides = cuts(edges)
        protected = set().union(*sides.values())
        for v in sorted(hubs):
            spokes = star(edges, v)
            if len(spokes) < 4:
                continue
            m = next((x for x in spokes if x not in protected and not x & f), None)
            if m is None:
                continue
            u = other(edges, m, v)
            del edges[m]
            i, j = star(edges, u)
            edges[i | j] = other(edges, i, u), other(edges, j, u)
            del edges[i], edges[j]
            counts["deletions"] += 1
            break
        else:
            for shore in sorted(sides, key=len):
                if shore & hubs:
                    continue
                inside = [m for m, (x, y) in edges.items() if x in shore and y in shore]
                if sum(inside) & f:
                    continue
                hidden |= sum(inside)
                for m in inside:
                    del edges[m]
                for m in sides[shore]:
                    a, b = edges[m]
                    edges[m] = min(shore), (a if b in shore else b)
                counts["contractions"] += 1
                break
            else:
                return sides, hidden
            continue


def cycles(edges):
    """The final cubic graph may be the two-vertex multigraph."""
    if len(vertices(edges)) == 2:
        assert len(edges) == 3
        return {i | j for i, j in combinations(edges, 2)}
    g = nx.Graph()
    for m, (x, y) in edges.items():
        g.add_edge(x, y, mask=m)
    assert g.size() == len(edges) and all(d == 3 for _, d in g.degree())
    assert nx.edge_connectivity(g) == 3
    return {sum(g[x][y]["mask"] for x, y in nx.utils.pairwise(c, cyclic=True))
            for c in nx.simple_cycles(g)}


def check(original, full, rims, f, counts):
    hub = {u: v for v, rim in rims.items() for u in rim}
    edges = {m: (hub.get(x, x), hub.get(y, y)) for m, (x, y) in original.items()
             if x not in hub or y not in hub}
    arc = {v: sum(m for m, (x, y) in original.items() if x in r and y in r)
           for v, r in rims.items()}
    external = {v: sum(star(edges, v)) for v in rims}
    sides, hidden = simplify(edges, set(rims), f, counts)
    terminal = vertices(edges)
    marks = {}

    for v, r in rims.items():
        ports = star(edges, v)

        def position(m):
            s, = (z for z in original[m & external[v]] if z in r)
            return r.index(s)

        def good(i, j):
            return 2 * abs(position(i) - position(j)) != len(r)

        if len(ports) == 3:
            marks[v] = next(i for i in ports if all(good(i, j) for j in ports if i != j))
            continue
        if len(ports) != 4 or f & sum(ports):
            continue
        for left, dl in sides.items():
            right = terminal - left - {v}
            if v in left or frozenset(right) not in sides:
                continue
            i, j = dl & set(ports)
            k, l = set(ports) - dl
            bypass, = dl - set(ports)
            if not (good(i, k) and good(j, l)):
                k, l = l, k
            assert good(i, k) and good(j, l)
            marks[v] = bypass
            for a, b in ((i, k), (j, l)):
                edges[a | b] = other(edges, a, v), other(edges, b, v)
                del edges[a], edges[b]
            counts["four-port replacements"] += 1
            break
    assert 2 * len(marks) >= len(rims)
    for v in rims.keys() - marks.keys():
        r = rims[v]
        at = {}
        for m in star(edges, v):
            s, = (z for z in original[m & external[v]] if z in r)
            at[s] = m
            edges[m] = s, other(edges, m, v)
        path = 0
        a = next(iter(at))
        start = r.index(a)
        for i in range(start, start + len(r)):
            x, y = r[i % len(r)], r[(i + 1) % len(r)]
            path |= next(m for m, pair in original.items() if set(pair) == {x, y})
            if y in at:
                edges[path] = a, y
                path, a = 0, y
        counts["expansions"] += 1

    assert sum(m & f != 0 for m in edges) == 1
    hidden |= sum(arc[v] for v in marks)
    projected = defaultdict(list)
    for c in full:
        projected[c & ~hidden].append(c)
    for m in cycles(edges):
        need = [v for v, p in marks.items() if m & p]
        assert projected[m]
        for c in projected[m]:
            choices = {c}
            for v in need:
                assert (c & external[v]).bit_count() == 2
                assert (c ^ arc[v]).bit_count() != c.bit_count()
                choices |= {z ^ arc[v] for z in choices}
            assert choices <= full
            assert all((z & f) == (m & f) for z in choices)
            counts["lifts including switches"] += len(choices)
        counts["reduced cycles"] += 1
    counts["instances"] += 1


def test(g, counts, specified=None):
    if nx.edge_connectivity(g) < 3:
        return
    edges = {1 << i: e for i, e in enumerate(g.edges())}
    full = cycles(edges)
    counts["graphs"] += 1
    if specified is not None:
        families = [specified]
    else:
        def extend(prefix, free, candidates):
            for i, r in enumerate(candidates):
                left = free - set(r)
                if not left or not nx.is_connected(g.subgraph(left)):
                    continue
                yield prefix + [r]
                space = left - {y for x in r for y in g[x]}
                yield from extend(prefix + [r], left, [
                    q for q in candidates[i + 1:] if space.issuperset(q)
                ])
        families = extend([], set(g), list(nx.chordless_cycles(g)))
    for family in families:
        rims = {-i: list(r) for i, r in enumerate(family, 1)}
        used = set().union(*family)
        for f, (x, y) in edges.items():
            if x not in used or y not in used:
                check(edges, full, rims, f, counts)


def chain():
    """Two cubic rim hubs, with a four-port rim between their shores."""
    g = nx.cycle_graph(4)
    rims = [list(g)]
    for k in (4, 11):
        rims.append([k, k + 1, k + 2])
        nx.add_cycle(g, rims[-1])
        for i in range(3):
            g.add_edge(k + i, k + i + 3)
            g.add_edge(k + i + 3, k + 6)
    g.add_edges_from([(7, 0), (8, 1), (9, 16), (14, 2), (15, 3)])
    return g, rims


if __name__ == "__main__":
    counts = Counter()
    g, rims = chain()
    test(g, counts, rims)
    assert counts["four-port replacements"]
    print("Chain", dict(counts), flush=True)
    counts.clear()
    for line in sys.stdin.buffer:
        test(nx.from_graph6_bytes(line.strip()), counts)
    print("Input", dict(counts))
