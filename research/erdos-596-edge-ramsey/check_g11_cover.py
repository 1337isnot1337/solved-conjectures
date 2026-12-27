"""Verification script for triangle-free-types.md:
1. Exhaustively verify that the 11-vertex Grotzsch graph G11 is not a cover graph.
2. Verify the tau_0 embedding of S_2([6])[2] and C_5[3] into G(Q, tau_0) and triangle-freeness.
"""

from fractions import Fraction


def build_g11():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, (i - 1) % 5))
        edges.append((5 + i, (i + 1) % 5))
        edges.append((10, 5 + i))
    return 11, edges


def is_cover_graph(n, edges):
    dir_adj = [[] for _ in range(n)]

    def reaches(src, dst, skip=None):
        seen = 1 << src
        stack = [src]
        while stack:
            u = stack.pop()
            for v in dir_adj[u]:
                if skip is not None and (u, v) == skip:
                    continue
                if v == dst:
                    return True
                bit = 1 << v
                if not (seen & bit):
                    seen |= bit
                    stack.append(v)
        return False

    def dfs(idx):
        if idx == len(edges):
            for u in range(n):
                for v in dir_adj[u]:
                    if reaches(u, v, skip=(u, v)):
                        return False
            return True
        u, v = edges[idx]
        for a, b in ((u, v), (v, u)):
            # Prune if b reaches a (directed cycle) or a reaches b (transitive chord)
            if reaches(b, a) or reaches(a, b):
                continue
            dir_adj[a].append(b)
            # Also check if adding a->b creates a transitive chord for any existing edge x->y
            # (wait: pruning only sound rules: adding a->b never removes an existing cycle/chord;
            #  final check guarantees completeness, and pruning b->a / a->b is sound because
            #  neither can ever be undone by adding later arcs!)
            if dfs(idx + 1):
                return True
            dir_adj[a].pop()
        return False

    return dfs(0)


def check_tau0_blowups():
    def adj_tau0(a, b):
        return (a[1] < b[0] < a[2] < b[1]) or (b[1] < a[0] < b[2] < a[1])

    # S_2([6])[2]
    N, M = 6, 2
    eps = Fraction(1, 10)
    delta = Fraction(1, 100)
    verts = {}
    for p in range(1, N + 1):
        for q in range(p + 1, N + 1):
            base = (Fraction(p) - eps, Fraction(p) + eps, Fraction(q))
            assert base[0] < base[1] < base[2]
            for j in range(M):
                t = tuple(c + j * delta for c in base)
                assert t[0] < t[1] < t[2]
                verts[(p, q, j)] = t

    keys = list(verts.keys())
    # Check all required edges of S_2([6])[2]
    for p in range(1, N + 1):
        for q in range(p + 1, N + 1):
            for r in range(q + 1, N + 1):
                for j1 in range(M):
                    for j2 in range(M):
                        assert adj_tau0(verts[(p, q, j1)], verts[(q, r, j2)])
    # Check independence of blowup fibers
    for p in range(1, N + 1):
        for q in range(p + 1, N + 1):
            for j1 in range(M):
                for j2 in range(j1 + 1, M):
                    assert not adj_tau0(verts[(p, q, j1)], verts[(p, q, j2)])
    # Check induced subgraph on these 30 vertices is triangle-free
    adj_set = {k: set() for k in keys}
    for i, u in enumerate(keys):
        for v in keys[i + 1 :]:
            if adj_tau0(verts[u], verts[v]):
                adj_set[u].add(v)
                adj_set[v].add(u)
    for u in keys:
        for v in adj_set[u]:
            assert not (adj_set[u] & adj_set[v]), "Found triangle!"

    # Check C_5[3] inside S_2([5])[3]: C_5 in S_2([5]) is (1,2)-(2,4)-(4,5)-(3,5)?
    # Better: explicit C_5 in S_2([5]): (1,2)-(2,3)-(3,4)-(4,5) and (1,2)-(2,5)? No, (1,2)-(2,4)-(4,5) and (1,3)-(3,5)?
    # Using two paths from (1,2) to (4,5): (1,2)-(2,4)-(4,5) (len 2) and (1,2)-(2,3)-(3,4)-(4,5) (len 3)!
    c5 = [(1, 2), (2, 3), (3, 4), (4, 5), (2, 4)]
    c5_verts = {}
    for idx, (p, q) in enumerate(c5):
        base = (Fraction(p) - eps, Fraction(p) + eps, Fraction(q))
        for j in range(3):
            c5_verts[(idx, j)] = tuple(c + j * delta for c in base)
    for idx in range(5):
        nxt = (idx + 1) % 5
        for j1 in range(3):
            for j2 in range(3):
                assert adj_tau0(c5_verts[(idx, j1)], c5_verts[(nxt, j2)])
    print("S_2([6])[2] (30 vertices, triangle-free) and C_5[3] (15 vertices) verified in G(Q, tau_0).")


if __name__ == "__main__":
    n, edges = build_g11()
    res = is_cover_graph(n, edges)
    print(f"G11 (n={n}, m={len(edges)}) is_cover_graph = {res}")
    assert res is False
    # Sanity check: C_5 IS a cover graph
    c5_edges = [(i, (i + 1) % 5) for i in range(5)]
    assert is_cover_graph(5, c5_edges) is True
    # Sanity check: K_3 is NOT a cover graph
    assert is_cover_graph(3, [(0, 1), (1, 2), (0, 2)]) is False
    check_tau0_blowups()
    print("ALL CHECKS PASSED.")
