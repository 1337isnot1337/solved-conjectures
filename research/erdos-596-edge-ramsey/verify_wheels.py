#!/usr/bin/env python3
"""Check the finite calculations in WHEELS.md, Sections 7 and 8.

Run with Python 3.10+ and the standard library. No argument is needed.
These are consistency checks, not a verification of the infinite Ramsey
construction, a Lean proof or a decision procedure for Problem 596.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import re


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def edge(u, v):
    return (u, v) if u < v else (v, u)


def triangles(n, edges):
    return [(i, j, k) for i, j, k in combinations(range(n), 3)
            if (i, j) in edges and (i, k) in edges and (j, k) in edges]


def boundary_rank(triples):
    """Sparse elimination over Q. Coordinates point from smaller to larger ID."""
    pivots = {}
    for i, j, k in triples:
        row = {(i, j): Fraction(1), (j, k): Fraction(1), (i, k): Fraction(-1)}
        while row:
            column = min(row)
            scale = row[column]
            if column not in pivots:
                pivots[column] = {c: v / scale for c, v in row.items()}
                break
            for c, v in pivots[column].items():
                row[c] = row.get(c, 0) - scale * v
                if not row[c]:
                    del row[c]
    return len(pivots)


def ordered_edges(triple, ranks):
    u, v, w = sorted(triple, key=ranks.__getitem__)
    return edge(u, v), edge(u, w), edge(v, w)


def solve(edges, triples, ranks):
    """Solve (4) by propagating integer differences between edge labels."""
    steps = {e: [] for e in edges}
    for triple in triples:
        left, long, right = ordered_edges(triple, ranks)
        for short, q, p in ((left, 0, 1), (right, 1, 0)):
            steps[long].append((short, q, p))
            steps[short].append((long, -q, -p))
    labels = {}
    for root in sorted(edges):
        if root in labels:
            continue
        labels[root] = (0, 0)
        stack = [root]
        while stack:
            e = stack.pop()
            q, p = labels[e]
            for f, dq, dp in steps[e]:
                value = (q + dq, p + dp)
                if f not in labels:
                    labels[f] = value
                    stack.append(f)
                elif labels[f] != value:
                    return None
    return labels


def weights(edges, triples, ranks, labels):
    check(set(labels) == edges, "wrong edge domain")
    top = max((q + p for q, p in labels.values()), default=0)
    w = {e: 1 << (top - q - p) for e, (q, p) in labels.items()}
    for t in triples:
        a, b, c = ordered_edges(t, ranks)
        check(labels[a][0] == labels[b][0] == labels[c][0] - 1, ("Q", t))
        check(labels[c][1] == labels[b][1] == labels[a][1] - 1, ("P", t))
        check(w[a] == w[c] and w[a] + w[c] == w[b], ("weight", t))
    return w


def integrate(n, ranks, w):
    links = [[] for _ in range(n)]
    for (i, j), value in w.items():
        delta = value if ranks[i] < ranks[j] else -value
        links[i].append((j, delta))
        links[j].append((i, -delta))
    h = {}
    for root in range(n):
        if root in h:
            continue
        h[root] = 0
        stack = [root]
        while stack:
            i = stack.pop()
            for j, delta in links[i]:
                if j in h:
                    if h[j] != h[i] + delta:
                        return None
                else:
                    h[j] = h[i] + delta
                    stack.append(j)
    check(all((h[i] - h[j]) % 3 for i, j in w), "improper potential coloring")
    return h


def printed_example(text):
    section = text.split("## 8. Cones", 1)[1].split("## Sources", 1)[0]
    check("F=C_7^2" in section, "missing graph name")
    tick = chr(96)
    rank_text = section.split("respective ranks $" + tick, 1)[1].split(tick, 1)[0]
    ranks = tuple(map(int, rank_text.split(",")))
    check(sorted(ranks) == list(range(7)), "ranks are not a permutation")
    blocks = re.findall(tick * 3 + r"math\n(.*?)\n" + tick * 3, section, re.S)
    check(len(blocks) == 2, "expected two label tables")

    def table(block):
        pairs = []
        for part in block.strip().removesuffix(".").split(r",\ "):
            match = re.fullmatch(r"\((-?\d+),(-?\d+)\)", part)
            check(match, ("cannot read pair", part))
            pairs.append(tuple(map(int, match.groups())))
        check(len(pairs) == 7, "each table must have seven pairs")
        return pairs

    starts, rim = map(table, blocks)
    cycle = [(i, (i + 1) % 7) for i in range(7)]
    edges = {edge(i, (i + d) % 7) for i in range(7) for d in (1, 2)}
    triples = triangles(7, edges)
    check(len(edges) == 14 and len(edges) - 7 + 1 == 8, "cycle dimension")
    check(len(triples) == boundary_rank(triples) == 7, "triangle rank")
    labels = {}
    for i, (a, b) in enumerate(starts):
        t = (i, (i + 1) % 7, (i + 2) % 7)
        check(tuple(sorted(t)) in triples, ("unexpected triple", t))
        values = ((a, b + 1), (a, b), (a + 1, b))
        for e, value in zip(ordered_edges(t, ranks), values, strict=True):
            check(labels.setdefault(e, value) == value, ("overlap", e))
    check([labels[edge(i, j)] for i, j in cycle] == rim, "rim table mismatch")
    check(max(q + p for q, p in labels.values()) == 0, "wrong exponent maximum")
    w = weights(edges, triples, ranks, labels)
    signed = [w[edge(i, j)] * (1 if ranks[i] < ranks[j] else -1) for i, j in cycle]
    check(sum(signed) == -2 and sum(x for x in signed if x > 0) == 4, signed)
    check("M=0" in section and "4-6=-2" in section, "printed maximum or sum")
    check(integrate(7, ranks, w) is None, "rim obstruction lost")
    colors = (0, 1, 2, 0, 1, 2, 3)
    check(all(colors[i] != colors[j] for i, j in edges), "four-color witness")
    check(not any(all(c[i] != c[j] for i, j in edges)
                  for c in product(range(3), repeat=7)), "three-color witness")
    return edges, triples, ranks, signed


def closes(ring, ranks):
    """Independent test for a ring of triangles, each with one private edge.

    Shared edges e[i] and e[i+1] meet at v in one triangle. Its free pair
    (a,b) cancels from the difference of their labels. The offsets from
    (a,b) depend only on whether the missing vertex is smallest or largest.
    Thus propagation around the ring succeeds exactly when both sums close.
    """
    dq = dp = 0
    for u, v, w in ring:
        x, y, z = ranks[u], ranks[v], ranks[w]
        dq += (x < min(y, z)) - (z < min(x, y))
        dp += (x > max(y, z)) - (z > max(x, y))
    return dq == dp == 0


def orders(n, edges, ring):
    triples = triangles(n, edges)
    check(sorted(tuple(sorted(t)) for t in ring) == triples, "incorrect triangle list")
    for i, (u, v, w) in enumerate(ring):
        check(edge(v, w) == edge(*ring[(i + 1) % len(ring)][:2]), "broken ring")
    shared = {edge(u, v) for u, v, w in ring}
    private = {edge(u, w) for u, v, w in ring}
    check(len(shared) == len(private) == len(ring) and shared.isdisjoint(private)
          and shared | private == edges, "bad ring edge partition")
    # The label-difference graph is connected here. Changing the root pair
    # only translates all labels and hence leaves the normalized weights fixed.
    feasible = integrable = 0
    for ranks in permutations(range(n)):
        labels = solve(edges, triples, ranks)
        check((labels is not None) == closes(ring, ranks), ("ring closure", ranks))
        if labels is not None:
            feasible += 1
            w = weights(edges, triples, ranks, labels)
            integrable += integrate(n, ranks, w) is not None
    return feasible, integrable


def base_properties(n, edges):
    """Two-color each component. A forest has n minus components edges."""
    neighbors = [[] for _ in range(n)]
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    bipartite = True
    components = 0
    colors = {}
    for root in range(n):
        if root in colors:
            continue
        components += 1
        colors[root] = 0
        stack = [root]
        while stack:
            v = stack.pop()
            for u in neighbors[v]:
                if u not in colors:
                    colors[u] = 1 - colors[v]
                    stack.append(u)
                elif colors[u] == colors[v]:
                    bipartite = False
    return bipartite, len(edges) > n - components


def three_colors(n, edges):
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    order = sorted(range(n), key=lambda i: -len(neighbors[i]))
    colors = {}

    def visit():
        if len(colors) == n:
            return True
        u = order[len(colors)]
        forbidden = {colors[v] for v in neighbors[u] if v in colors}
        for c in range(3):
            if c not in forbidden:
                colors[u] = c
                if visit():
                    return True
                del colors[u]
        return False

    return colors if visit() else None


def width_two_or_less(n, edges):
    # Filling the neighbors of a degree-two vertex and removing it contracts
    # one incident edge. Conversely its closed neighborhood is a bag of size
    # at most three that can be attached to a bag covering the filled edge.
    neighbors = {i: set() for i in range(n)}
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    while neighbors:
        v = min(neighbors, key=lambda u: len(neighbors[u]))
        if len(neighbors[v]) > 2:
            return False
        adj = neighbors.pop(v)
        for i in adj:
            neighbors[i].remove(v)
            neighbors[i].update(adj - {i})
    return True


def cone(n, base):
    return base | {(i, n) for i in range(n)}


def check_cones():
    counts = Counter()
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            base = {e for k, e in enumerate(pairs) if mask >> k & 1}
            bipartite, cyclic = base_properties(n, base)
            edges = cone(n, base)
            triples = triangles(n + 1, edges)
            # The cone is connected, including when the base is empty.
            check(boundary_rank(triples) == len(edges) - n, ("rank", n, mask))
            colors = three_colors(n + 1, edges)
            check((colors is not None) == bipartite, ("color", n, mask))
            check(width_two_or_less(n + 1, edges) == (not cyclic), ("width", n, mask))
            # Color order is a positive witness. For the other bases test
            # just the index order here. The wheel tests below use all orders.
            ranks = [(colors[i], i) if colors else (0, i) for i in range(n + 1)]
            labels = solve(edges, triples, ranks)
            check((labels is not None) == bipartite, ("labels", n, mask))
            if labels is not None:
                w = weights(edges, triples, ranks, labels)
                check(integrate(n + 1, ranks, w) is not None, ("integrate", n, mask))
            counts[bipartite, cyclic] += 1
    check(counts.total() == 33868, "incomplete cone sweep")
    check(counts == {(True, False): 3272, (True, True): 2333, (False, True): 28263},
          ("unexpected cone counts", counts))
    return counts


def main():
    text = Path(__file__).with_name("WHEELS.md").read_text(encoding="utf-8")
    edges, triples, ranks, signed = printed_example(text)
    check(solve(edges, triples, ranks) is not None, "printed order rejected")
    print("C7 squared: chromatic number 4, signed triangle rank 7, cycle dimension 8")
    print(f"Signed rim increments {signed}, sum {sum(signed)}")
    ring = [(i, (i + 1) % 7, (i + 2) % 7) for i in range(7)]
    counts = orders(7, edges, ring)
    check(counts == (840, 0), ("square orders", counts))
    print("C7 squared: 840 of 5040 orders admit labels, none integrates")
    for n in (4, 5, 6):
        rim = {edge(i, (i + 1) % n) for i in range(n)}
        edges = cone(n, rim)
        ring = [(i, n, (i + 1) % n) for i in range(n)]
        good, integrated = orders(n + 1, edges, ring)
        check(good == integrated == {4: 72, 5: 0, 6: 2280}[n], ("wheel", n))
        print(f"Cone over C{n}: {good} orders admit labels, {integrated} integrate")
    counts = check_cones()
    print(f"All {counts.total()} cones over labelled bases on 0 through 6 vertices passed")
    print(f"Forests {counts[True, False]}, bipartite with cycles {counts[True, True]}, "
          f"nonbipartite {counts[False, True]}")


if __name__ == "__main__":
    main()
