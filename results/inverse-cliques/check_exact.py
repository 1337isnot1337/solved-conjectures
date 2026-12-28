#!/usr/bin/env python3
"""Exact checks of the two families in PROOF.md. Standard library only."""
from itertools import product


def need(ok, what):
    """Stop with exit status 1 if a check fails. Also works under python3 -O."""
    if not ok: raise SystemExit("FAILED: " + what)


def check(points, base, H, adjacent, A, B, label):
    """H: list of permutations of points as dicts, acting on the right. A, B: sets of points."""
    H = [tuple(h[x] for x in points) for h in H]; index = {x: i for i, x in enumerate(points)}
    need(len(set(H)) == len(points) == len(H), label + ": order of H")
    comp = lambda g, h: tuple(h[index[y]] for y in g)          # first g, then h
    HS = set(H); o = index[base]
    need(all(comp(g, h) in HS for g in H for h in H), label + ": H closed")
    at = {h[o]: h for h in H}; need(len(at) == len(points), label + ": H regular")
    edges = [(x, y) for x in points for y in points if x != y and adjacent(x, y)]
    need(all(adjacent(h[index[x]], h[index[y]]) for h in H for x, y in edges), label + ": H preserves the graph")
    need(base in A and base in B, label + ": both sets contain the identity")
    need(all(x == y or adjacent(x, y) for x in A for y in A), label + ": A is a clique")
    need(all(x == y or not adjacent(x, y) for x in B for y in B), label + ": B is a coclique")
    need(len(A) * len(B) == len(H), label + ": |A||B| = |H|")
    inverse = lambda h: tuple(points[i] for i in sorted(range(len(points)), key=lambda i: index[h[i]]))
    Ai = {inverse(at[x])[o] for x in A}
    bad = [(x, y) for x in Ai for y in Ai if x != y and not adjacent(x, y)]
    need(bad, label + ": A^-1 is not a clique")
    AB = {comp(at[a], at[b])[o] for a in A for b in B}
    noncommuting = any(comp(g, h) != comp(h, g) for g in H for h in H)
    print(f"{label}: |H| = {len(H)}, |A| = {len(A)}, |B| = {len(B)}, non-adjacent pair in A^-1: {bad[0]}, |AB| = {len(AB)}, H non-abelian: {noncommuting}")
    need(noncommuting, label + ": H non-abelian"); return len(AB)


def grid(n):
    pts = [(x, y) for x in range(n) for y in range(n)]
    H = [{(x, y): ((x + a) % n, (y + b) % n) for x, y in pts} for a in range(n) for b in range(n) if (a - b) % 2 == 0]
    H += [{(x, y): ((y + a) % n, (x + 1 + b) % n) for x, y in pts} for a in range(n) for b in range(n) if (a - b) % 2 == 0]
    adj = lambda p, q: p != q and (p[0] == q[0] or p[1] == q[1])
    diag = {(i, i) for i in range(n)}
    ab = check(pts, (0, 0), H, adj, {(0, j) for j in range(n)}, diag, f"grid n={n}")
    mixed = {(i, i) for i in range(n - 2)} | {(n - 2, n - 1), (n - 1, n - 2)}
    ab = check(pts, (0, 0), H, adj, {(0, j) for j in range(n)}, mixed, f"grid n={n}, second coclique")
    need(ab < n * n, f"grid n={n}: AB is not H for the second coclique")


for n in (4, 6, 8): grid(n)

# Bilinear forms graph on 2 x 2 matrices over F_4, elements 0..3 with 2 = w, 3 = w + 1.
MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
V = [tuple(v) for v in product(range(4), repeat=4)]                 # (a, b, c, d) = [[a, b], [c, d]]
add = lambda v, w: tuple(x ^ y for x, y in zip(v, w))
det = lambda v: MUL[v[0]][v[3]] ^ MUL[v[1]][v[2]]
adj = lambda v, w: v != w and det(add(v, w)) == 0
T = lambda v: (v[0], v[2], v[1], v[3])
chi = lambda v: v[0] & 1                                             # additive, invariant under transposition
H = [{v: add(v, u) for v in V} if chi(u) == 0 else {v: add(T(v), u) for v in V} for u in V]
A = {(a, b, 0, 0) for a in range(4) for b in range(4)}
B = {(a, b, MUL[2][b], a ^ b) for a in range(4) for b in range(4)}   # a + b J with J^2 + J + w = 0
check(V, (0, 0, 0, 0), H, adj, A, B, "2x2 matrices over F_4")
print("all checks passed")
