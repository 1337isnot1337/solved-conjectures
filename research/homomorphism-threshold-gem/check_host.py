"""Small checks for the graphs in Section 3 of PROOF.md (gem = one vertex joined to a path on 4 vertices).

For small k and N the script builds the graph G, checks by exhaustive search that no neighbourhood
contains a path on 4 vertices, compares the minimum degree with the formula, and checks with a SAT
solver that G has no homomorphism to K_4. Requires python-sat. Runs in a few seconds.
"""
from itertools import product
from pysat.solvers import Solver


def host(k, N):
    """k: arc length. Types are 0..3k-1, each type has N vertices. |A| = 2kN."""
    adj = {}

    def edge(u, v):
        assert u != v
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    A = [("a", i) for i in range(2 * k * N)]
    B = [("b", x, i) for x in range(3 * k) for i in range(N)]
    for a, b in product(A, B):
        edge(a, b)
    cycles = list(product(range(k), (1, 2)))
    for c in cycles:
        theta = c[0]
        for i in range(9):
            edge(("v", c, i), ("v", c, (i + 1) % 9))
            for b in B:
                if ((b[1] - theta) % (3 * k)) // k != i % 3:
                    edge(("v", c, i), b)
    for theta in range(k):
        c, d = (theta, 1), (theta, 2)
        for i, j in product(range(9), repeat=2):
            y, z = ("y", theta, i, j), ("z", theta, i, j)
            edge(y, z)
            for s in (0, 1):
                edge(y, ("v", c, (i + s) % 9))
                edge(z, ("v", d, (j + s) % 9))
            for a in A:
                edge(y, a)
                edge(z, a)
    return adj


def has_p4(adj, S):
    """Is there a path on 4 vertices (as a subgraph) inside the vertex set S?"""
    inside = {u: adj[u] & S for u in S}
    for u in S:
        for v in inside[u]:
            left, right = inside[u] - {v}, inside[v] - {u}
            if left and right and not (left == right and len(left) == 1):
                return True
    return False


def colourable(adj, q):
    index = {v: i for i, v in enumerate(adj)}
    with Solver(name="cadical153") as s:
        for v, i in index.items():
            s.add_clause([q * i + c + 1 for c in range(q)])
            for u in adj[v]:
                if index[u] < i:
                    for c in range(q):
                        s.add_clause([-(q * i + c + 1), -(q * index[u] + c + 1)])
        return s.solve()


if __name__ == "__main__":
    for k, N in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 1)):
        G = host(k, N)
        gem = any(has_p4(G, G[v]) for v in G)
        big = 5 * k * N
        print(f"k={k} N={N}: {len(G)} vertices, contains a gem: {gem}, "
              f"minimum degree at least 2kN: {min(map(len, G.values())) >= 2 * k * N}, "
              f"|A|+|B| = {big}, 4-colourable: {colourable(G, 4)}, 5-colourable: {colourable(G, 5)}")
