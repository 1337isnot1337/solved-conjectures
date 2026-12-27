#!/usr/bin/env python3
"""Exact checks for the counterexamples to Achour's saturation conjecture.

G(D) consists of a vertex v joined to the vertex w of D disjoint lobes. A lobe
is K_{D,D} with one edge ab replaced by the path a-p-w-q-b. chain(D, N) joins N
copies of G(D) in a row by the edges p_2 p_1'.

The proof in PROOF.md does not depend on this script. Standard library only.
"""
from functools import lru_cache
from itertools import combinations
import random


def lobe_edges(D, name):
    X = [name("a")] + [name(f"x{i}") for i in range(1, D)]
    Y = [name("b")] + [name(f"y{i}") for i in range(1, D)]
    a, b, p, w, q = X[0], Y[0], name("p"), name("w"), name("q")
    edges = [(x, y) for x in X for y in Y if (x, y) != (a, b)]
    return edges + [(a, p), (p, w), (w, q), (q, b)]


def chain(D, N):
    edges, order = [], []
    for c in range(N):
        for j in range(1, D + 1):
            name = lambda s: (c, j, s)
            edges += lobe_edges(D, name) + [((c, 0, "v"), name("w"))]
            order += [name(f"x{i}") for i in range(1, D)] + [name(f"y{i}") for i in range(1, D)]
            order += [name("a"), name("b"), name("p"), name("q"), name("w")]
            if j == 1:
                order.append((c, 0, "v"))
        if c:
            edges.append(((c - 1, 2, "p"), (c, 1, "p")))
    return edges, order


def adjacency(edges, order):
    adj = {v: set() for v in order}
    for x, y in edges:
        assert x != y and y not in adj[x], "not simple"
        adj[x].add(y)
        adj[y].add(x)
    return adj


def connected(adj):
    first = next(iter(adj))
    seen, todo = {first}, [first]
    while todo:
        for u in adj[todo.pop()] - seen:
            seen.add(u)
            todo.append(u)
    return len(seen) == len(adj)


def sweep(adj, order, extend, final):
    """Minimum cost over all vertex labellings, one vertex at a time."""
    pos = {v: k for k, v in enumerate(order)}
    last = {v: max([pos[v]] + [pos[u] for u in adj[v]]) for v in order}
    active, table = [], {(): 0}
    for k, v in enumerate(order):
        back = [j for j, u in enumerate(active) if u in adj[v]]
        active.append(v)
        keep = [j for j, u in enumerate(active) if last[u] > k]
        gone = [j for j, u in enumerate(active) if last[u] <= k]
        new = {}
        for state, cost in table.items():
            for full, extra in extend(state, back):
                if all(full[j] in final for j in gone):
                    key = tuple(full[j] for j in keep)
                    if new.get(key, 10**9) > cost + extra:
                        new[key] = cost + extra
        table, active = new, [active[j] for j in keep]
    return table[()]


def matching_step(state, back):
    # U: unmatched in the end. P: to be matched later. M: matched.
    if all(state[j] != "U" for j in back):
        yield state + ("U",), 0
    yield state + ("P",), 0
    for j in back:
        if state[j] == "P":
            yield state[:j] + ("M",) + state[j + 1:] + ("M",), 1


def domination_step(state, back):
    # D: chosen. C: has a chosen neighbour. N: still needs one.
    if any(state[j] == "D" for j in back):
        yield state + ("C",), 0
    else:
        yield state + ("N",), 0
        t = list(state)
        for j in back:
            t[j] = "C"
        yield tuple(t) + ("D",), 1


def saturation(adj, order):
    return sweep(adj, order, matching_step, "UM")


def independent_domination(adj, order):
    return sweep(adj, order, domination_step, "DC")


def branching_saturation(edges, limit):
    """Second method: is there a maximal matching with at most `limit` edges?

    Some edge at an uncovered edge xy has to be used, so branch on those edges.
    An edge meets at most 2*Delta-1 edges, which prunes the search.
    """
    names = {v: i for i, v in enumerate(sorted({v for e in edges for v in e}, key=str))}
    E = [(1 << names[x]) | (1 << names[y]) for x, y in edges]
    near = [[f for f in E if f & e] for e in E]
    most = max(map(len, near))

    @lru_cache(maxsize=None)
    def go(used, left):
        open_edges = [k for k, e in enumerate(E) if not e & used]
        if not open_edges:
            return True
        if len(open_edges) > most * left:
            return False
        k = min(open_edges, key=lambda t: sum(not f & used for f in near[t]))
        return any(go(used | f, left - 1) for f in near[k] if not f & used)

    return go(0, limit)


def brute(adj, order):
    edges = [(x, y) for x, y in combinations(order, 2) if y in adj[x]]
    i = min(k for k in range(1, len(order) + 1) for S in combinations(order, k)
            if all(y not in adj[x] for x, y in combinations(S, 2))
            and all(v in S or adj[v] & set(S) for v in order))
    for k in range(len(order)):
        for M in combinations(edges, k):
            used = {v for e in M for v in e}
            if len(used) == 2 * k and all(x in used or y in used for x, y in edges):
                return k, i


def main():
    rng = random.Random(28)
    for _ in range(200):
        order = list(range(rng.randint(2, 7)))
        density = rng.choice((0.3, 0.5, 0.8))
        edges = [e for e in combinations(order, 2) if rng.random() < density]
        adj = adjacency(edges, order)
        got = saturation(adj, order), independent_domination(adj, order)
        assert got == brute(adj, order)
        assert not edges or (branching_saturation(edges, got[0])
                             and not branching_saturation(edges, got[0] - 1))
    print("both methods agree with exhaustive search on 200 small random graphs")

    for D, N in ((3, 1), (4, 1), (5, 1), (3, 2), (3, 3), (3, 4), (4, 2)):
        edges, order = chain(D, N)
        adj = adjacency(edges, order)
        n = len(order)
        assert connected(adj) and max(map(len, adj.values())) == D
        assert n == N * (D + 1) * (2 * D + 1)
        i, s = independent_domination(adj, order), saturation(adj, order)
        bound = (D * i + 1) // 2
        assert i == N * (2 * D + 1)
        assert s >= N * D * (D + 1) - (N - 1)
        assert s > bound
        if N == 1:
            assert s == D * (D + 1) and s - bound == D // 2
        print(f"Delta={D} copies={N}: n={n} m={len(edges)} i={i} s={s} conjectured bound={bound}", flush=True)

    edges, _ = chain(3, 1)
    assert branching_saturation(edges, 12) and not branching_saturation(edges, 11)
    print("branching search on the 28-vertex graph: 12 edges suffice, 11 do not")


if __name__ == "__main__":
    main()
