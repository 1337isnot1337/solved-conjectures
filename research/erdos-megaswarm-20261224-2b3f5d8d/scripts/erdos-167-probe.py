#!/usr/bin/env python3
"""Quick exploratory probe for Erdos #167 (Tuza's conjecture: tau(G) <= 2*nu(G))."""
import itertools
import random
import time
import numpy as np
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import csc_matrix

def get_triangles(n, edges):
    adj = [set() for _ in range(n)]
    edge_id = {}
    for idx, (u, v) in enumerate(edges):
        if u > v: u, v = v, u
        adj[u].add(v)
        adj[v].add(u)
        edge_id[(u, v)] = idx
    tris = []
    for u in range(n):
        nu = [v for v in adj[u] if v > u]
        nu.sort()
        for i, v in enumerate(nu):
            for w in nu[i+1:]:
                if w in adj[v]:
                    tris.append((edge_id[(u, v)], edge_id[(u, w)], edge_id[(v, w)]))
    return tris

def tuza_exact(n, edges, compute_lp=True):
    tris = get_triangles(n, edges)
    m = len(edges)
    t = len(tris)
    if t == 0:
        return 0, 0, 0.0
    # Build incidence matrix A of shape (m, t): A[e, k] = 1 iff edge e in triangle k
    rows, cols, vals = [], [], []
    for k, (e1, e2, e3) in enumerate(tris):
        rows.extend([e1, e2, e3])
        cols.extend([k, k, k])
        vals.extend([1.0, 1.0, 1.0])
    A = csc_matrix((vals, (rows, cols)), shape=(m, t))

    # 1. Packing number nu(G): max sum y_k s.t. A y <= 1, y in {0, 1}
    res_nu = milp(
        c=-np.ones(t),
        integrality=np.ones(t),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, -np.inf, np.ones(m)),
    )
    nu = int(round(-res_nu.fun))

    # 2. Transversal number tau(G): min sum x_e s.t. A^T x >= 1, x in {0, 1}
    res_tau = milp(
        c=np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A.T, np.ones(t), np.inf),
    )
    tau = int(round(res_tau.fun))

    nu_star = 0.0
    if compute_lp:
        res_lp = linprog(c=-np.ones(t), A_ub=A, b_ub=np.ones(m), bounds=(0, 1), method='highs')
        nu_star = float(-res_lp.fun)
    return nu, tau, nu_star

def complete_edges(n):
    return [(i, j) for i in range(n) for j in range(i+1, n)]

def split_edges(a, b):
    edges = [(i, j) for i in range(a) for j in range(i+1, a)]
    for i in range(a):
        for j in range(a, a+b):
            edges.append((i, j))
    return edges

def circulant_edges(n, S):
    Sset = set(x % n for x in S) | set((-x) % n for x in S)
    edges = []
    for i in range(n):
        for j in range(i+1, n):
            if (j - i) in Sset:
                edges.append((i, j))
    return edges

def blowup_edges(base_n, base_edges, parts):
    # parts: list of sizes for each base vertex
    verts = []
    cur = 0
    for sz in parts:
        verts.append(list(range(cur, cur + sz)))
        cur += sz
    edges = []
    for u, v in base_edges:
        for x in verts[u]:
            for y in verts[v]:
                edges.append((min(x, y), max(x, y)))
    return cur, edges

print("=== 1. Complete graphs K_n ===")
for n in range(4, 12):
    nu, tau, ns = tuza_exact(n, complete_edges(n))
    print(f"K_{n:2d}: nu={nu:2d}, tau={tau:2d}, nu*={ns:6.2f}, tau/nu={tau/nu:.4f}, tau/nu*={tau/ns:.4f}, nu*/nu={ns/nu:.4f}")

print("\n=== 2. Balanced blowups of K_4 and K_5 ===")
for k, name in [(4, "K4"), (5, "K5")]:
    be = complete_edges(k)
    for t in [1, 2, 3]:
        n, e = blowup_edges(k, be, [t]*k)
        nu, tau, ns = tuza_exact(n, e)
        print(f"{name}[{t}] (n={n:2d}, m={len(e):3d}): nu={nu:3d}, tau={tau:3d}, nu*={ns:6.2f}, tau/nu={tau/nu:.4f}")

print("\n=== 3. Unbalanced blowups of K_4 ===")
be4 = complete_edges(4)
for parts in [(1,1,1,2), (1,1,2,2), (1,2,2,2), (1,1,1,3), (1,2,2,3), (2,2,2,3), (1,1,2,3)]:
    n, e = blowup_edges(4, be4, parts)
    nu, tau, ns = tuza_exact(n, e)
    print(f"K4{parts} (n={n}): nu={nu:2d}, tau={tau:2d}, nu*={ns:6.2f}, tau/nu={tau/nu:.4f}")

print("\n=== 4. Dense circulants n=7..13 ===")
best_circ = []
for n in range(7, 14):
    half = list(range(1, n//2 + 1))
    best_r = (0, None)
    for r in range(2, len(half)+1):
        for S in itertools.combinations(half, r):
            e = circulant_edges(n, S)
            nu, tau, ns = tuza_exact(n, e, compute_lp=True)
            if nu > 0 and tau / nu > best_r[0]:
                best_r = (tau / nu, (n, S, nu, tau, ns))
    if best_r[1]:
        nn, S, nu, tau, ns = best_r[1]
        print(f"n={nn:2d}: best S={S} -> nu={nu:2d}, tau={tau:2d}, nu*={ns:6.2f}, tau/nu={tau/nu:.4f}")
