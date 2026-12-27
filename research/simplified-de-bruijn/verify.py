#!/usr/bin/env python3
"""Checks for the word-representability of simplified de Bruijn graphs. Standard library only.

verify.py            brute-force check of the orientation in Theorem 1 on S(n,k) for small n, k
verify.py cnf FILE   write the CNF used for Theorem 2 (S_1(3,5) has no semi-transitive orientation)
verify.py cnf2 FILE  write a second encoding of the same conditions, built from words instead of the graph,
                     without assuming a source
"""
import itertools, sys

# ---------------------------------------------------------------- Theorem 1
PLUS = {(1, 1, 1), (1, 0, 0), (1, 0, 1), (0, 0, 1)}     # 1 = D (x_i >= x_{i+1}), 0 = A (x_i < x_{i+1})

def is_plus(w):
    return tuple(int(w[i] >= w[i + 1]) for i in range(3)) in PLUS

def check_rule(n, k):
    """Orient S(n,k) by the rule; test acyclicity and that no directed path of length >= 3 joins adjacent vertices."""
    words = list(itertools.product(range(k), repeat=n))
    out = {w: set() for w in words}
    for u in words:
        for c in range(k):
            v = u[1:] + (c,)
            if v != u:
                (out[u] if is_plus(u) else out[v]).add(v if is_plus(u) else u)
    for u in words:
        assert all(u not in out[v] for v in out[u]), "edge oriented both ways"
    indeg = dict.fromkeys(words, 0)
    for u in words:
        for v in out[u]:
            indeg[v] += 1
    queue = [w for w in words if indeg[w] == 0]
    for u in queue:                                       # Kahn's algorithm
        for v in out[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                queue.append(v)
    assert len(queue) == len(words), "directed cycle"
    for u in words:                                       # walks of length exactly 3, then any longer
        layer = {y for x in out[u] for y in out[x]}
        seen, stack = set(), [z for y in layer for z in out[y]]
        while stack:
            z = stack.pop()
            if z in seen:
                continue
            seen.add(z)
            stack.extend(out[z])
        assert not (seen & out[u]), "directed path of length >= 3 between adjacent vertices"
    return len(words)

# ---------------------------------------------------------------- S_1(3,5)
def s135_cnf(path):
    """CNF of necessary conditions for a semi-transitive orientation of S_1(3,5), from its 3-cycles and 4-cycles only.

    One variable per edge.  A directed triangle is forbidden.  In a 4-cycle, three edges in the same rotational
    direction are forbidden: the fourth edge would close a directed cycle or a shortcut, since there is no K_4.
    By Kitaev and Sun's lemma the vertex 012 may be assumed to be a source.
    """
    words = [w for w in itertools.product(range(5), repeat=3) if w[0] != w[1] != w[2]]
    adj = {w: set() for w in words}
    for u in words:
        for c in range(5):
            v = u[1:] + (c,)
            if v in adj and v != u:
                adj[u].add(v)
                adj[v].add(u)
    assert not any(adj[u] & adj[v] & adj[w] for u in words for v in adj[u] for w in adj[u] & adj[v]), "K_4"
    var = {}
    for u in words:
        for v in sorted(adj[u]):
            if u < v:
                var[u, v] = len(var) // 2 + 1
                var[v, u] = -var[u, v]
    clauses, count = [], {3: 0, 4: 0}
    for a in words:                                       # each cycle once: least vertex first, then smaller neighbour
        for b in sorted(adj[a]):
            for c in sorted(adj[b]):
                if a < b and a < c and b < c and c in adj[a]:
                    count[3] += 1
                    e = [var[a, b], var[b, c], var[c, a]]
                    clauses += [e, [-x for x in e]]
                for d in sorted(adj[c]):
                    if a < b < d and a < c and c != a and d != b and d in adj[a]:
                        count[4] += 1
                        e = [var[a, b], var[b, c], var[c, d], var[d, a]]
                        for t in itertools.combinations(e, 3):
                            clauses += [list(t), [-x for x in t]]
    clauses += [[var[(0, 1, 2), y]] for y in sorted(adj[0, 1, 2])]
    n = len(var) // 2
    with open(path, "w") as f:
        f.write(f"p cnf {n} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
    return len(words), n, count, len(clauses)

def s135_cnf2(path):
    """Second encoding.  The edge apqc (a != p != q != c) joins apq and pqc; variable e(apqc): directed apq -> pqc.

    The edges with middle letters pq form a K_{4,4}.  An acyclic orientation of it without a directed path of three
    arcs has e(apqc) depending only on apq or only on pqc; t(pq) says which.  No source is assumed.
    """
    var, clauses = {}, []
    def v(*key):
        return var.setdefault(key, len(var) + 1)
    for w in itertools.product(range(5), repeat=4):
        a, p, q, c = w
        if a != p != q != c:
            e, t, g, h = v("e", w), v("t", p, q), v("g", (a, p, q)), v("h", (p, q, c))
            clauses += [[-t, -g, e], [-t, g, -e], [t, -h, e], [t, h, -e]]
    for w in itertools.product(range(5), repeat=4):
        rot = [w[i:] + w[:i] for i in range(4)]
        if w == min(rot) and all(w[i] != w[i - 1] for i in range(4)):
            e = [v("e", x) for x in rot]
            if w[:2] == w[2:]:                            # abab and baba are the same edge read in both directions
                clauses += [e[:2], [-x for x in e[:2]]]
            else:                                         # 4-cycle of rotations
                for t in itertools.combinations(e, 3):
                    clauses += [list(t), [-x for x in t]]
    for a, b, c in itertools.permutations(range(5), 3):
        if a < b and a < c:                               # triangle abc, bca, cab
            e = [v("e", (a, b, c, a)), v("e", (b, c, a, b)), v("e", (c, a, b, c))]
            clauses += [e, [-x for x in e]]
    with open(path, "w") as f:
        f.write(f"p cnf {len(var)} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
    return len(var), len(clauses)

if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "cnf":
        v, e, cyc, m = s135_cnf(sys.argv[2])
        print(f"S_1(3,5): {v} vertices, {e} edges, {cyc[3]} triangles, {cyc[4]} 4-cycles, {m} clauses -> {sys.argv[2]}")
    elif len(sys.argv) == 3 and sys.argv[1] == "cnf2":
        print("second encoding: %d variables, %d clauses" % s135_cnf2(sys.argv[2]))
    else:
        for n, k in [(4, k) for k in range(1, 7)] + [(5, k) for k in range(1, 5)] + [(6, 1), (6, 2), (6, 3), (7, 2), (7, 3), (8, 2)]:
            print(f"S({n},{k}): {check_rule(n, k)} vertices, orientation is semi-transitive", flush=True)
