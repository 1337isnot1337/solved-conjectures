"""Check the lower-bound graphs G(L, h) of PROOF.md for small parameters.

For each (m, k, L, h) the program tests
  1. the number of vertices and the minimum degree,
  2. that G(L, h) does not contain the following part of J: k disjoint edges and
     m-1 pairs of vertices outside Y, with all edges between different pairs and
     between the pairs and the ends of the edges,
  3. as a control, that G(L, h) contains it as soon as all edges between A_0 and
     B_0 are present.
Needs python-sat. Ends with OK. A wrong result gives exit status 1.
"""
import sys
from itertools import combinations
from pysat.solvers import Cadical153


def host(m, k, L, h, complete=False):
    V, part, Y = [], {}, set()

    def new(name, r, y=False):
        V.append(name)
        part[name] = r
        if y:
            Y.add(name)
        return name

    P = [new(("x", j, e), 1, True) for j in range(k - 1) for e in (1, 2)]
    P.append(new("p", 1, True))
    size = (2 * k - 1) * L
    for i in range(h):
        new(("a", i), 1)
        new(("b", i), 2)
    for i in range(size):
        new(("A", i), 1)
        new(("B", i % (2 * k - 1), i), 2)
        for r in range(3, m + 1):
            new(("V", r, i), r)
    for r in range(2, m + 1):
        for j in range(k - 1):
            for e in (1, 2):
                new(("z", r, j, e), r, True)

    def adjacent(v, w):
        if part[v] > part[w]:
            v, w = w, v
        if part[v] == part[w]:
            if "p" in (v, w):
                other = w if v == "p" else v
                return other[0] == "a"
            if v[0] == w[0] == "x":
                return v[1] == w[1]
            if v[0] == w[0] == "z":
                return v[2] == w[2]
            return False
        if v in P and w[0] == "B":
            return w[1] != P.index(v)
        if v[0] == "a" and w[0] == "z":
            return False
        if v[0] == "a" and w[0] == "b":
            return complete or v[1] == w[1]
        return True

    E = {frozenset((v, w)) for v, w in combinations(V, 2) if adjacent(v, w)}
    return V, E, Y


def has_pattern(V, E, Y, m, k):
    n = len(V)
    size = 2 * k + 2 * (m - 1)          # 0..2k-1 are the ends, then m-1 pairs
    var = lambda q, v: q * n + v + 1
    group = lambda q: (q - 2 * k) // 2 if q >= 2 * k else -1
    pat = {(2 * j, 2 * j + 1) for j in range(k)}
    pat |= {(q, r) for q, r in combinations(range(size), 2) if group(q) != group(r)}
    with Cadical153() as sat:
        for q in range(size):
            sat.add_clause([var(q, v) for v in range(n)])
            for v, w in combinations(range(n), 2):
                sat.add_clause([-var(q, v), -var(q, w)])
        for v in range(n):
            for q, r in combinations(range(size), 2):
                sat.add_clause([-var(q, v), -var(r, v)])
            if V[v] in Y:
                for q in range(2 * k, size):
                    sat.add_clause([-var(q, v)])
        for v, w in combinations(range(n), 2):
            if frozenset((V[v], V[w])) not in E:
                for q, r in pat:
                    sat.add_clause([-var(q, v), -var(r, w)])
                    sat.add_clause([-var(q, w), -var(r, v)])
        return sat.solve()


def main():
    ok = True
    for m, k, L, h in [(2, 2, 1, 2), (2, 2, 2, 3), (2, 3, 1, 2), (3, 2, 1, 2),
                       (3, 2, 1, 3), (3, 3, 1, 2), (4, 2, 1, 2)]:
        V, E, Y = host(m, k, L, h)
        deg = {v: 0 for v in V}
        for e in E:
            for v in e:
                deg[v] += 1
        K = m * (k - 1) + 1
        right = (len(V) == m * (2 * k - 1) * L + 2 * h + 2 * K - 1
                 and min(deg.values()) >= (m - 1) * (2 * k - 1) * L - L
                 and len(Y) == 2 * K - 1)
        free = not has_pattern(V, E, Y, m, k)
        control = has_pattern(*host(m, k, L, h, complete=True), m, k)
        print(f"m={m} k={k} L={L} h={h}: {len(V)} vertices, degrees {right}, "
              f"no J {free}, control {control}", flush=True)
        ok = ok and right and free and control
    print("OK" if ok else "WRONG")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
