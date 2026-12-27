"""Exact breadth-first check of the odd girth in Proposition 5 for small parameters.

The graph is built from T with s and m given and t=(g+2)s+1. The symmetric group on [n]
acts transitively on each X_i, and every odd cycle meets some X_i, so one start vertex per i suffices.
The two templates are vertex-transitive, so the start index 0 suffices. Run with a case number 0, 1 or 2, or with no argument for all.
A failed check prints FAILED and gives exit status 1, also under python -O.
"""
import itertools, sys
import numpy as np

def need(ok, what):
    if not ok: sys.exit("FAILED: "+what)

def run(T_edges, k, g, m, s, t=None):
    n = 2*m+s; t = (g+2)*s+1 if t is None else t
    S = np.array([[1 if v in c else 0 for v in range(n)] for c in map(set, itertools.combinations(range(n), m))], dtype=np.float32)
    disj = (S @ S.T) == 0
    Y = ((np.arange(2**n)[:, None] >> np.arange(n)) & 1).astype(np.float32)*2-1
    XY = ((2*S-1) @ Y.T) >= t
    deg = XY.sum(1); need(deg.min() == deg.max() and deg[0] > 0, "degrees into Y")
    nb = [[j for a, b in T_edges for j in ((b,) if a == i else (a,) if b == i else ())] for i in range(k)]
    first = None
    for i0 in (0,):
        X = np.zeros((k, len(S)), bool); X[i0, 0] = True
        Yv = np.zeros((k, 2**n), bool); Z = np.zeros(k, bool)
        for step in range(1, g+5):
            X2 = np.zeros_like(X); Y2 = np.zeros_like(Yv)
            for i in range(k):
                for j in nb[i]:
                    if X[j].any(): X2[i] |= disj[X[j]].any(0)
                if Yv[i].any(): X2[i] |= XY[:, Yv[i]].any(1)
                if X[i].any(): Y2[i] |= XY[X[i]].any(0)
                if Z[i]: Y2[i] |= True
            Z2 = Yv.any(1); X, Yv, Z = X2, Y2, Z2
            if step % 2 and X[i0, 0]:
                first = step if first is None else min(first, step); break
    print(f"T: {k} vertices, g={g}, n={n}, m={m}, s={s}, t={t}, share of Y: {deg[0]/2**n:.3f}, shortest odd closed walk up to length {g+4}: {first}")
    return first

tri = [(0,1),(1,2),(0,2)]; c5 = [(i,(i+1)%5) for i in range(5)]
cases = [(tri, 3, 3, 5, 1), (tri, 3, 3, 6, 1), (c5, 5, 5, 6, 1)]
if len(sys.argv) > 2 or sys.argv[1:] not in ([], ['0'], ['1'], ['2']):
    print("usage: check_host.py [0|1|2]", file=sys.stderr); sys.exit(2)
for T_edges, k, g, m, s in ([cases[int(sys.argv[1])]] if len(sys.argv) > 1 else cases):
    need(run(T_edges, k, g, m, s) == g+4, "shortest odd closed walk")
print("negative control, t too small, walk of length g+2 expected:")
need(run(*cases[0], t=1) == 5, "negative control")
print("OK")
