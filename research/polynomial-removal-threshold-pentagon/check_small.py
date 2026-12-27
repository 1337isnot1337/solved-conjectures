"""Small independent test of the statements in PROOF.md.

Part 1: Lemma 4 by listing all homomorphisms from H8 to the 12-vertex pattern graph.
Part 2: Theorem 2 in the limit, for small weighted graphs. A weighted graph has U units of weight 1/U and
W vertices of weight 0. Every vertex must have at least D units as neighbours (density D/U). We look for such
a graph without a homomorphism from H8 that is not C5-colourable, with a SAT solver and with one clause for
each C5-colouring met on the way. For D/U = 1/3 there must be none. The controls must find one.

Usage: python3 -B check_small.py [quick]     needs python-sat
"""
import sys, time
from itertools import combinations
from pysat.solvers import Cadical153
from pysat.card import CardEnc

H8 = [(i, (i + 1) % 8) for i in range(8)] + [(0, 4), (2, 6)]


def fail(msg):
    print("ERROR:", msg)
    sys.exit(1)


def homs(edges, n, nb, verts, order):
    """all homomorphisms from the graph (n, edges) to the graph with neighbourhoods nb"""
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    f = {}

    def rec(k):
        if k == n:
            yield dict(f)
            return
        v = order[k]
        cand = set(verts)
        for w in adj[v]:
            if w in f:
                cand &= nb[f[w]]
        for x in sorted(cand, key=str):
            f[v] = x
            yield from rec(k + 1)
            del f[v]

    yield from rec(0)


def part1():
    lab = ["A1", "B1", "A2", "B2", "B1", "A1", "B2", "A2"]
    edges = H8 + [(i, lab[i]) for i in range(8)] + [("A1", "B1"), ("A2", "B2")]
    verts = list(range(8)) + ["A1", "B1", "A2", "B2"]
    nb = {v: set() for v in verts}
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    all_h = list(homs(H8, 8, nb, verts, [0, 4, 1, 2, 3, 6, 5, 7]))
    if not all_h or any(set(h.values()) != set(range(8)) for h in all_h):
        fail("Lemma 4")
    print("Lemma 4:", len(all_h), "homomorphisms, all of them bijections onto 0..7")


def c5_colouring(n, nb):
    """a homomorphism to C5 or None"""
    order, seen = [], set()
    while len(order) < n:      # most coloured neighbours first
        v = max((x for x in range(n) if x not in seen), key=lambda x: (len(nb[x] & seen), len(nb[x])))
        order.append(v)
        seen.add(v)
    col = {}

    def rec(k):
        if k == n:
            return True
        v = order[k]
        cand = set(range(5))
        for w in nb[v]:
            if w in col:
                cand &= {(col[w] + 1) % 5, (col[w] - 1) % 5}
        for c in sorted(cand):
            col[v] = c
            if rec(k + 1):
                return True
            del col[v]
        return False

    return dict(col) if rec(0) else None


def h8_hom(n, nb):
    """Lemma 3 used directly: two edges with four linked pairs"""
    es = [(a, b) for a in range(n) for b in nb[a] if a < b]
    linked = lambda x, y: bool(nb[x] & nb[y])
    for i, (a, b) in enumerate(es):
        for c, d in es[i:]:
            if linked(a, c) and linked(a, d) and linked(b, c) and linked(b, d):
                return True
    return False


def search(U, D, W, forbid_h8, limit):
    n = U + W
    pairs = list(combinations(range(n), 2))
    e = {}
    for k, (a, b) in enumerate(pairs):
        e[a, b] = e[b, a] = k + 1
    top = len(pairs)
    s = Cadical153()
    if forbid_h8:
        r = {}
        for a, b in pairs:
            top += 1
            r[a, b] = r[b, a] = top
        for a, b in pairs:
            for w in range(n):
                if w != a and w != b:
                    s.add_clause([-e[a, w], -e[b, w], r[a, b]])
        for i, (a, b) in enumerate(pairs):
            for c, d in pairs[i:]:
                s.add_clause([-e[a, b], -e[c, d]] + [-r[x, y] for x in (a, b) for y in (c, d) if x != y])
    else:
        for a, b, c in combinations(range(n), 3):
            s.add_clause([-e[a, b], -e[a, c], -e[b, c]])
    for v in range(n):
        lits = [e[v, u] for u in range(U) if u != v]
        card = CardEnc.atleast(lits, D, top_id=top)
        top = max(top, card.nv)
        for cl in card.clauses:
            s.add_clause(cl)
    t0, rounds = time.time(), 0
    while s.solve():
        model = set(x for x in s.get_model() if x > 0)
        nb = [set() for _ in range(n)]
        for a, b in pairs:
            if e[a, b] in model:
                nb[a].add(b)
                nb[b].add(a)
        if forbid_h8 and h8_hom(n, nb):
            fail("the encoding admits a homomorphic image of H8")
        if any(len([u for u in nb[v] if u < U]) < D for v in range(n)):
            fail("degree condition")
        col = c5_colouring(n, nb)
        if col is None:
            return "found", rounds, [sorted(x) for x in nb]
        s.add_clause([e[a, b] for a, b in pairs if (col[a] - col[b]) % 5 not in (1, 4)])
        rounds += 1
        if time.time() - t0 > limit:
            return "time", rounds, None
    return "none", rounds, None


def main():
    quick = "quick" in sys.argv[1:]
    part1()
    T = 60 if quick else 1500
    # (units, degree, weightless vertices, forbid H8, expected)
    runs = [(6, 2, 2, False, "found"), (7, 2, 8, True, "found"),
            (6, 2, 3, True, "none"), (6, 2, 4, True, "none"), (6, 2, 5, True, "none"), (6, 2, 6, True, "none"),
            (9, 3, 2, True, "none"), (9, 3, 3, True, "none"), (6, 2, 7, True, "none"), (9, 3, 4, True, "none")]
    for U, D, W, forb, want in runs:
        t = time.time()
        got, rounds, g = search(U, D, W, forb, T)
        print(f"units {U}, degree {D}, weightless {W}, H8 forbidden {forb}: {got}"
              f" ({rounds} colourings, {time.time() - t:.0f} s)", flush=True)
        if g:
            print("   neighbourhoods:", g, flush=True)
        if got == "time":
            print("   not finished, no conclusion", flush=True)
        elif got != want:
            fail(f"expected {want}")
    print("OK (unfinished runs, if any, are marked above)")


main()
