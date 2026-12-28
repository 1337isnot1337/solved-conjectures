"""Finite checks for the graphs G_{k,N} in PROOF.md. The gem is a vertex joined to a path on 4 vertices.

For five small pairs (k, N) the program builds the graph from the description in the proof and tests
- the number of vertices, the minimum degree and the neighbours of the vertices y and z in the cycles,
- by exhaustive search that no neighbourhood contains a path on 4 vertices,
- with a SAT solver whether the graph is 4-colourable. It must not be for k >= 2, because 3k > 4.
Two changed graphs are negative controls. One contains a gem, the other is 4-colourable.
Requires python-sat. Runs in a few seconds. A wrong result prints FAILED and gives exit status 1,
also under python -O.
"""
import sys
from itertools import product

from pysat.solvers import Solver


def need(ok, what):
    if not ok:
        sys.exit("FAILED: " + what)


def host(k, N, matching=True, cycle=9):
    """k is the length of an arc. There are 3k types with N vertices each, and |A| = 2kN."""
    adj = {}

    def edge(u, v):
        need(u != v, "loop")
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    A = [("a", i) for i in range(2 * k * N)]
    B = [("b", x, i) for x in range(3 * k) for i in range(N)]
    for a, b in product(A, B):
        edge(a, b)
    for theta, side in product(range(k), (1, 2)):
        for i in range(cycle):
            v = ("v", theta, side, i)
            edge(v, ("v", theta, side, (i + 1) % cycle))
            for b in B:
                if ((b[1] - theta) % (3 * k)) // k != i % 3:
                    edge(v, b)
    for theta, i, j in product(range(k), range(cycle), range(cycle)):
        y, z = ("y", theta, i, j), ("z", theta, i, j)
        if matching:
            edge(y, z)
        for s in (0, 1):
            edge(y, ("v", theta, 1, (i + s) % cycle))
            edge(z, ("v", theta, 2, (j + s) % cycle))
        for a in A:
            edge(y, a)
            edge(z, a)
    return adj


def has_p4(adj, S):
    """Does the graph induced by S contain a path on 4 vertices as a subgraph?"""
    inside = {u: adj[u] & S for u in S}
    for u in S:
        for v in inside[u]:
            left, right = inside[u] - {v}, inside[v] - {u}
            if left and right and len(left | right) >= 2:
                return True
    return False


def has_gem(adj):
    return any(has_p4(adj, adj[v]) for v in adj)


def colourable(adj, q):
    index = {v: i for i, v in enumerate(adj)}
    var = lambda v, c: q * index[v] + c + 1
    with Solver(name="cadical153") as solver:
        for v in adj:
            solver.add_clause([var(v, c) for c in range(q)])
            for u in adj[v]:
                if index[u] < index[v]:
                    for c in range(q):
                        solver.add_clause([-var(u, c), -var(v, c)])
        if not solver.solve():
            return False
        true = {x for x in solver.get_model() if x > 0}
    colour = {v: next(c for c in range(q) if var(v, c) in true) for v in adj}
    need(all(colour[u] != colour[v] for u in adj for v in adj[u]), "colouring returned by the solver")
    return True


def main():
    for k, N in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 1)):
        G = host(k, N)
        four = colourable(G, 4)
        need(len(G) == 5 * k * N + 180 * k, "number of vertices")
        need(min(map(len, G.values())) >= 2 * k * N, "minimum degree")
        for y in G:
            if y[0] in "yz":
                ends = [u for u in G[y] if u[0] == "v"]
                need(len(ends) == 2 and ends[1] in G[ends[0]], "y and z see the ends of a cycle edge")
        need(not has_gem(G), "gem-free")
        need(four == (k == 1), "4-colourable exactly for k = 1")
        print(f"k={k} N={N}: {len(G)} vertices, gem-free, 4-colourable: {four}")
    need(has_gem(host(1, 1, cycle=8)), "control: 8-cycles instead of 9-cycles give a gem")
    need(colourable(host(2, 1, matching=False), 4), "control: 4-colourable without the edges yz")
    print("controls as expected")
    print("OK")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        print("usage: check_host.py", file=sys.stderr)
        sys.exit(2)
    main()
