"""Floating-point check of cycles.json: two pinned systems, each with two edges, in which
label 1 depends on label 0 on one edge and label 0 depends on label 1 on the other.
Edges are listed in an admissible order. Usage: python3 check_cycles.py"""
import json, os
import numpy as np
for s in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cycles.json"))):
    r = s["order"]; c = np.array(s["centers"]); A = np.array(s["matrices"]); arrows = []
    for E, b in zip(s["edges"], s["coefficients"]):
        b = np.array(b); assert len(set(E)) == r and b.min() > 0
        F = np.hstack([A[i] for i in E])
        eq = sum(bi * (A[i] @ A[i].T - np.outer(c[i], c[i])) for bi, i in zip(b, E)) - np.eye(2 * r)
        g = np.linalg.solve(F, c[E].T).T.reshape(r, r, 2)      # g[j, i] = gamma_ij in positions
        later = max(np.abs(g[j, i]).max() for j in range(r) for i in range(j, r))
        rng = np.random.default_rng(0); vol = []
        for _ in range(500):
            a = rng.uniform(0, 2 * np.pi, r)
            X = np.array([c[i] + A[i] @ [np.cos(u), np.sin(u)] for i, u in zip(E, a)])
            vol.append(np.linalg.slogdet(X @ X.T)[1])
        p0, p1 = E.index(0), E.index(1)
        first, second = (p0, p1) if p0 < p1 else (p1, p0)
        size = np.linalg.norm(g[second, first]); arrows.append((E[first], E[second]))
        print(f"order {r}, edge {E}: equation error {np.abs(eq).max():.1e}, forbidden terms {later:.1e}, "
              f"log-volume spread {np.ptp(vol):.1e}, condition {np.linalg.cond(F):.1f}, "
              f"label {E[second]} depends on {E[first]} with size {size:.4f}")
        assert np.abs(eq).max() < 1e-12 and later < 1e-12 and np.ptp(vol) < 1e-11 and size > 1e-3
    assert arrows[0] == arrows[1][::-1]
print("both examples pass")
