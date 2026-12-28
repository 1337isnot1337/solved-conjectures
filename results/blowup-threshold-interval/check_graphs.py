"""Check the lower-bound graphs G(L, h) of PROOF.md for small parameters.

For each (k, N, L, h) the program tests
  1. the number of vertices and the minimum degree,
  2. that G(L, h) has no k disjoint edges with two common neighbours outside Y,
     which is the property that excludes J,
  3. as a control, that such a configuration exists as soon as all edges
     between A_0 and B_0 are present.
Needs python-sat. Ends with OK. A wrong result gives exit status 1.
"""
import sys
from itertools import combinations
from pysat.solvers import Cadical153


def host(k, N, L, h, complete=False):
    kap, M = k - 1, N + 1
    V, side, E, Y = [], {}, set(), set()

    def new(name, s, y=False):
        V.append(name)
        side[name] = s
        if y:
            Y.add(name)
        return name

    def join(x, y):
        E.add(frozenset((x, y)))

    s = {(i, e): new(("s", i, e), "A", True) for i in range(1, N + 1) for e in (1, 2)}
    p = new("p", "A", True)
    a = [new(("a", i), "A") for i in range(h)]
    astar = [new(("A", i), "A") for i in range((M + kap) * L)]
    z = {(j, e): new(("z", j, e), "B", True) for j in range(kap) for e in (1, 2)}
    b = [new(("b", i), "B") for i in range(h)]
    D = {(j, e): [new(("D", j, e, l), "B") for l in range(L)]
         for j in range(M) for e in (1, 2)}

    def points(i, e):
        """Neighbours in B_* of the first (e=1) or second (e=2) end of object i."""
        T = {(i + r) % M for r in range(kap)}
        return [v for (j, f), block in D.items() for v in block if j in T or f == e]

    for i in range(1, N + 1):
        join(s[i, 1], s[i, 2])
        for e in (1, 2):
            for v in points(i, e):
                join(s[i, e], v)
            if i <= kap:
                for v in b:
                    join(s[i, e], v)
    for v in points(M, 1):
        join(p, v)
    for i in range(h):
        join(p, a[i])
        join(p, b[i])
        for v in points(M, 2):
            join(a[i], v)
        for j in range(h):
            if complete or i == j:
                join(a[i], b[j])
    for j in range(kap):
        join(z[j, 1], z[j, 2])
    for x in astar:
        for v in V:
            if side[v] == "B":
                join(x, v)
    return V, E, Y


def has_pattern(V, E, Y, k):
    """Are there k disjoint edges and two vertices outside Y joined to all ends?"""
    m = len(V)
    P = 2 * k + 2                       # 0..2k-1 are the ends, then two vertices of U
    var = lambda q, v: q * m + v + 1
    pat = {(2 * j, 2 * j + 1) for j in range(k)}
    pat |= {(q, u) for q in range(2 * k) for u in (2 * k, 2 * k + 1)}
    with Cadical153() as sat:
        for q in range(P):
            sat.add_clause([var(q, v) for v in range(m)])
            for v, w in combinations(range(m), 2):
                sat.add_clause([-var(q, v), -var(q, w)])
        for v in range(m):
            for q, r in combinations(range(P), 2):
                sat.add_clause([-var(q, v), -var(r, v)])
            if V[v] in Y:
                sat.add_clause([-var(2 * k, v)])
                sat.add_clause([-var(2 * k + 1, v)])
        for v, w in combinations(range(m), 2):
            if frozenset((V[v], V[w])) not in E:
                for q, r in pat:
                    sat.add_clause([-var(q, v), -var(r, w)])
                    sat.add_clause([-var(q, w), -var(r, v)])
        return sat.solve()


def main():
    ok = True
    for k, N, L, h in [(2, 1, 1, 2), (2, 1, 2, 3), (2, 2, 1, 3), (2, 2, 2, 2),
                       (2, 3, 1, 2), (3, 2, 1, 2), (3, 2, 2, 2), (3, 3, 1, 3),
                       (3, 5, 1, 2), (4, 3, 1, 2)]:
        V, E, Y = host(k, N, L, h)
        kap, M = k - 1, N + 1
        deg = {v: 0 for v in V}
        for e in E:
            for v in e:
                deg[v] += 1
        right = (len(V) == (3 * M + kap) * L + 2 * h + 2 * N + 2 * kap + 1
                 and min(deg.values()) >= (M + kap) * L
                 and len(Y) == 2 * N + 2 * k - 1)
        free = not has_pattern(V, E, Y, k)
        control = has_pattern(*host(k, N, L, h, complete=True), k)
        print(f"k={k} N={N} L={L} h={h}: {len(V)} vertices, degrees {right}, "
              f"no J {free}, control {control}", flush=True)
        ok = ok and right and free and control
    print("OK" if ok else "WRONG")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
