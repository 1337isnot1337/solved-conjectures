#!/usr/bin/env python3
"""Fast local simulated-annealing + structured-family probe for Erdos #167 (Tuza's conjecture)."""
import random, time
import numpy as np
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import csc_matrix

def get_triangles(n, edges):
    adj = [set() for _ in range(n)]
    edge_id = {}
    for idx, (u, v) in enumerate(edges):
        if u > v: u, v = v, u
        adj[u].add(v); adj[v].add(u)
        edge_id[(u, v)] = idx
    tris = []
    for u in range(n):
        nu = sorted(v for v in adj[u] if v > u)
        for i, v in enumerate(nu):
            for w in nu[i+1:]:
                if w in adj[v]:
                    tris.append((edge_id[(u, v)], edge_id[(u, w)], edge_id[(v, w)]))
    return tris

def tuza_exact(n, edges, lp=False):
    tris = get_triangles(n, edges)
    m, t = len(edges), len(tris)
    if t == 0:
        return 0, 0, 0.0
    rows, cols, vals = [], [], []
    for k, (e1, e2, e3) in enumerate(tris):
        rows.extend([e1, e2, e3]); cols.extend([k, k, k]); vals.extend([1.0, 1.0, 1.0])
    A = csc_matrix((vals, (rows, cols)), shape=(m, t))
    r1 = milp(c=-np.ones(t), integrality=np.ones(t), bounds=Bounds(0, 1),
              constraints=LinearConstraint(A, -np.inf, np.ones(m)))
    nu = int(round(-r1.fun))
    r2 = milp(c=np.ones(m), integrality=np.ones(m), bounds=Bounds(0, 1),
              constraints=LinearConstraint(A.T, np.ones(t), np.inf))
    tau = int(round(r2.fun))
    ns = 0.0
    if lp:
        rlp = linprog(c=-np.ones(t), A_ub=A, b_ub=np.ones(m), bounds=(0, 1), method='highs')
        ns = float(-rlp.fun)
    return nu, tau, ns

def test_family():
    # 1. Check K_n for n=4..10
    print("=== K_n ===")
    for n in range(4, 10):
        e = [(i,j) for i in range(n) for j in range(i+1,n)]
        nu, tau, ns = tuza_exact(n, e, lp=True)
        print(f"K_{n}: nu={nu}, tau={tau}, nu*={ns:.2f}, tau-2nu={tau-2*nu}, tau/nu={tau/nu:.4f}")

    # 2. Check Baron-Kahn style: E_A = triangle-free (C5, Petersen, Andrasfai, Clebsch) + Y joined to X
    print("\n=== Split E_A (tri-free) + K_sbar ===")
    # C5 + s vertices
    c5 = [(0,1),(1,2),(2,3),(3,4),(0,4)]
    for s in range(1, 5):
        e = list(c5) + [(i, 5+j) for i in range(5) for j in range(s)]
        nu, tau, ns = tuza_exact(5+s, e, lp=True)
        print(f"C5 + {s}K1: nu={nu}, tau={tau}, nu*={ns:.2f}, tau/nu={tau/nu:.4f}")

    # Petersen (10v, 15e, 3-reg) + s vertices
    pet = [(0,1),(1,2),(2,3),(3,4),(0,4), (5,7),(7,9),(9,6),(6,8),(8,5),
           (0,5),(1,6),(2,7),(3,8),(4,9)]
    for s in range(1, 5):
        e = list(pet) + [(i, 10+j) for i in range(10) for j in range(s)]
        nu, tau, ns = tuza_exact(10+s, e, lp=True)
        print(f"Pet + {s}K1: nu={nu}, tau={tau}, nu*={ns:.2f}, tau/nu={tau/nu:.4f}")

    # 3. Gluing K5's along shared edges / triangles / K4's!
    print("\n=== K5 / K4 amalgamations ===")
    # Two K5 sharing 2 vertices (1 edge): 8v
    k5a = [(i,j) for i in range(5) for j in range(i+1,5)]
    for shared in [1, 2, 3, 4]:
        # second K5 on range(5-shared, 10-shared)
        n2 = 10 - shared
        es = set(k5a)
        for i in range(5-shared, n2):
            for j in range(i+1, n2):
                es.add((i, j))
        nu, tau, ns = tuza_exact(n2, sorted(es), lp=True)
        print(f"2xK5 sharing {shared}v (n={n2}): nu={nu}, tau={tau}, nu*={ns:.2f}, tau-2nu={tau-2*nu}, tau/nu={tau/nu:.4f}")

    # 4. Random edge-flip hill climbing from K_9, K_10, K_11 trying to maximize (tau - 2*nu, tau/nu)
    print("\n=== Quick hill climb (n=9,10,11) ===")
    t0 = time.time()
    rng = random.Random(42)
    for n in [9, 10, 11]:
        all_e = [(i,j) for i in range(n) for j in range(i+1,n)]
        best_global = (-999, 0.0, None)
        for trial in range(5):
            if time.time() - t0 > 8.0:
                break
            p = rng.uniform(0.45, 0.85)
            cur = set(e for e in all_e if rng.random() < p)
            nu, tau, _ = tuza_exact(n, sorted(cur))
            score = (tau - 2*nu, tau / nu if nu > 0 else 0.0)
            for step in range(40):
                if time.time() - t0 > 8.0:
                    break
                e = rng.choice(all_e)
                if e in cur: cur.remove(e)
                else: cur.add(e)
                nu2, tau2, _ = tuza_exact(n, sorted(cur))
                sc2 = (tau2 - 2*nu2, tau2 / nu2 if nu2 > 0 else 0.0)
                if sc2 >= score:
                    score = sc2
                    if sc2[0] > best_global[0] or (sc2[0] == best_global[0] and sc2[1] > best_global[1]):
                        best_global = (sc2[0], sc2[1], (nu2, tau2, len(cur)))
                else:
                    if e in cur: cur.remove(e)
                    else: cur.add(e)
        print(f"n={n}: best diff={best_global[0]}, ratio={best_global[1]:.4f}, info={best_global[2]}")

test_family()
