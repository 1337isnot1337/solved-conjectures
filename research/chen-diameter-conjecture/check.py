"""Finite tests for the ball comparison in PROOF.md.

All transport and branch identities are checked on every root. For the
linear identities we compare coefficients of the vertex values. For the
quadratic ones we check a basis and the pairwise sums of its elements.
No part of the diameter proof depends on these examples.
"""

from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor


def incidence(points, lines):
    return [
        {points + j for j, line in enumerate(lines) if i in line}
        for i in range(points)
    ] + [set(line) for line in lines]


def examples():
    # Arguments after the graph are s, a, c.
    for s in range(2, 9):
        n = 2 * s
        yield f"cycle {n}", [{(i-1) % n, (i+1) % n} for i in range(n)], s, 0, 2

    graph = [{j for j in range(9) if i != j and (i//3 == j//3 or i % 3 == j % 3)}
             for i in range(9)]
    yield "rook", graph, 2, 1, 2

    # Two different pairs of degrees on the two sides.
    yield "subdivision", incidence(6, list(combinations(range(6), 2))), 3, 0, 2
    lines = [[3*x + (m*x + b) % 3 for x in range(3)]
             for m in range(3) for b in range(3)]
    lines += [[3*x + y for y in range(3)] for x in range(3)]
    yield "affine plane", incidence(9, lines), 3, 0, 3

    # Disjoint triples after removing the Fano lines.
    triples = [set(t) for t in combinations(range(1, 8), 3) if reduce(xor, t)]
    yield "Coxeter", [{j for j, u in enumerate(triples) if not u & t}
                      for t in triples], 4, 1, 2

    # Signed words. The fifth generator is the product of the other four.
    def step(x, i):
        parity = bin(x & ((1 << i) - 1)).count("1") % 2
        return x ^ (1 << i) ^ (parity << 4)

    graph = [{step(x, i) for i in range(4)} | {reduce(step, range(4), x)}
             for x in range(32)]
    yield "Wells", graph, 3, 3, 4

    # Brouwer's modular construction, https://aeb.win.tue.nl/graphs/Perkel.html
    graph = [set() for _ in range(57)]
    for v in range(57):
        i, j = divmod(v, 19)
        for k in range(19):
            if pow(k-j, 3, 19) == pow(2, 6*i, 19):
                w = 19*((i+1) % 3) + k
                graph[v].add(w)
                graph[w].add(v)
    yield "Perkel", graph, 3, 3, 3

    pairs = list(combinations(range(6), 2))
    matchings = [m for m in combinations(range(15), 3)
                 if len(set().union(*(pairs[i] for i in m))) == 6]
    yield "pairs and partitions", incidence(15, matchings), 4, 0, 3


def layers(G, x, t, a, c):
    rings = [{x}]
    first = {}
    ball = {x}
    for i in range(1, t+2):
        prev = rings[-1]
        if i <= t:
            assert all(not (G[y] & prev) for y in prev)
        else:
            assert all(len(G[y] & prev) == a for y in prev)
        ring = set().union(*(G[y] for y in prev)) - ball
        assert ring
        for u in ring:
            back = G[u] & prev
            if i <= t:
                p, = back
                first[u] = u if p == x else first[p]
            else:
                assert len(back) == c
        rings.append(ring)
        if i <= t:
            ball |= ring
    return ball, rings[t], rings[t+1], first


def check(G, s, a, c):
    t = s-1
    deg = set(map(len, G))
    k = max(deg)
    r = k-1
    n = len(G)
    for x, nbr in enumerate(G):
        assert x not in nbr and all(x in G[y] for y in nbr)
    data = [layers(G, x, t, a, c) for x in range(n)]
    count = 0
    for x, (ball, Z, W, first) in enumerate(data):
        for y in G[x]:
            ball2, Z2, _, first2 = data[y]
            U = {u for u in Z if first[u] != y}
            V = {v for v in Z2 if first2[v] != x}
            assert len(U) == len(V)
            assert len(ball) == len(ball2) and len(ball)*r >= k*len(U)
            assert U-V == ball-ball2 and V-U == ball2-ball
            lhs = Counter({v: c-1 for v in ball2})
            lhs.subtract({u: c-1 for u in ball})
            rhs = Counter()
            for u in U:
                to = G[u] & V
                assert len(to) + (c-a)*(u in V) == c-1
                for v in to:
                    rhs[v] += 1
                    rhs[u] -= 1
            assert all(lhs[z] == rhs[z] for z in range(n))

        if s == 2 or len(deg) > 1:
            continue
        m = len(Z)
        assert m == k*r**(t-1)
        nb = sorted(G[x])
        reached = {v: {y for y in nb if v in data[y][1]} for v in Z | W}
        for v in Z | W:
            assert reached[v] == {first[u] for u in G[v] & Z}
            assert len(reached[v]) == len(G[v] & Z)
        L = {u: G[u] & (Z | W) for u in Z}
        for size in (1, 2):
            for p in combinations(nb[1:], size):
                h = {y: int(y in p) for y in nb}
                h[nb[0]] = -size
                T = {u: h[first[u]] for u in Z}
                g = {v: sum(h[y] for y in reached[v]) for v in Z | W}
                M = sum(q*q for q in T.values())
                gz, gw = (sum(g[v]**2 for v in ring) for ring in (Z, W))
                assert k*M == m*sum(q*q for q in h.values())
                assert r*sum(T[u]*g[u] for u in Z) == -a*M
                assert r*(gz+gw) == ((k-c)*r + a*(c-a))*M
                assert gz+gw <= r*M
                lhs = Counter()
                for y in nb:
                    for v in data[y][0]:
                        lhs[v] += h[y]*(c-1)
                rhs = Counter()
                squares = rowsum = 0
                for u in Z:
                    assert len(L[u]) == r
                    assert sum(g[v] for v in L[u]) == (k-c)*T[u] + (a-c)*g[u]
                    sigma = 0
                    for v in L[u]:
                        w = g[v] - T[u]
                        squares += w*w
                        sigma += w
                        rhs[v] += w
                        rhs[u] -= w
                    assert sigma == -(c-1)*T[u] - (c-a)*g[u]
                    rowsum += sigma
                assert not rowsum
                assert all(lhs[v] == rhs[v] for v in range(n))
                assert squares == (a-2)*gz + (c-2)*gw + r*M
                assert squares <= (c-1)*r*M
                count += 1
    return sum(map(len, G)), count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    edges = directions = 0
    for name, graph, s0, a0, c0 in examples():
        e, d = check(graph, s0, a0, c0)
        edges += e
        directions += d
        print(name, "edges", e, "directions", d)
    print("Total directed edges", edges, "test directions", directions)
