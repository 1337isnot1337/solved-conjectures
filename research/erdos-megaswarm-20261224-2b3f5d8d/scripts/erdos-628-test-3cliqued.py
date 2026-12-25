import itertools, random
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np

# For a 3-partite graph H on parts A, B, C, compute p(H) = max(2t + e) via MILP or fast exact solver
def compute_p_3part(n, edges, tris):
    # edges: list of (u, v), tris: list of (u, v, w)
    # variables: x_e for edges (weight 1), y_t for tris (weight 2)
    ne = len(edges)
    nt = len(tris)
    nv = ne + nt
    if nv == 0:
        return 0
    c = np.array([-1.0]*ne + [-2.0]*nt)
    A = np.zeros((n, nv))
    for idx, (u, v) in enumerate(edges):
        A[u, idx] = 1
        A[v, idx] = 1
    for idx, (u, v, w) in enumerate(tris):
        A[u, ne + idx] = 1
        A[v, ne + idx] = 1
        A[w, ne + idx] = 1
    res = milp(c=c, integrality=np.ones(nv), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A, 0, 1))
    return int(round(-res.fun))

def alpha_graph(n, adj_mask):
    best = 0
    def bk(cands, sz):
        nonlocal best
        if sz + cands.bit_count() <= best:
            return
        if cands == 0:
            best = sz
            return
        m = cands
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            cands ^= lsb
            bk(cands & ~adj_mask[v] & ~(1 << v), sz + 1)
    bk((1 << n) - 1, 0)
    return best

def analyze_3part_circulant(m, S_AB, S_BC, S_CA):
    # Parts: A = 0..m-1, B = m..2m-1, C = 2m..3m-1
    # Edge (a, b) iff (b - a) % m in S_AB, etc.
    n = 3 * m
    adj = [0] * n
    edges = []
    for i in range(m):
        for d in S_AB:
            j = (i + d) % m
            u, v = i, m + j
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            edges.append((u, v))
        for d in S_BC:
            j = (i + d) % m
            u, v = m + i, 2*m + j
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            edges.append((u, v))
        for d in S_CA:
            j = (i + d) % m
            u, v = 2*m + i, j
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            edges.append((u, v))
    tris = []
    for a in range(m):
        for b in range(m):
            if (adj[a] >> (m + b)) & 1:
                for c in range(m):
                    if ((adj[a] >> (2*m + c)) & 1) and ((adj[m + b] >> (2*m + c)) & 1):
                        tris.append((a, m + b, 2*m + c))
    alp = alpha_graph(n, adj)
    pH = compute_p_3part(n, edges, tris)
    chiG = n - pH
    if alp >= chiG:
        return None
    # Check if EVERY non-edge (u,v) of H preserves pH!
    # By Z_m symmetry, only need to check u=0 in A with v in A\{0}, u=0 in A with non-nbr v in B, etc.
    # Let's check ALL non-edges of the form (0, v) for u in {0, m, 2m}
    dc = True
    for u in [0, m, 2*m]:
        for v in range(n):
            if v == u or ((adj[u] >> v) & 1):
                continue
            es = [e for e in edges if u not in e and v not in e]
            ts = [t for t in tris if u not in t and v not in t]
            if compute_p_3part(n, es, ts) < pH:
                dc = False
                break
        if not dc:
            break
    return (chiG, alp, pH, dc)

# Test m=4, 5, 6 symmetric 3-partite circulants (same S for all 3 pairs, or different)
for m in [4, 5, 6]:
    all_S = []
    for mask in range(1, 1 << m):
        S = [d for d in range(m) if (mask >> d) & 1]
        if 1 <= len(S) <= m - 1:
            all_S.append(S)
    print(f"Testing m={m} (n={3*m}), symmetric S_AB=S_BC=S_CA ({len(all_S)} subsets)...")
    found = 0
    for S in all_S:
        res = analyze_3part_circulant(m, S, S, S)
        if res is not None:
            chiG, alp, pH, dc = res
            if dc:
                print(f"  !!! DOUBLE-CRITICAL 3-CLIQUED HIT: m={m} S={S} chi={chiG} omega={alp} pH={pH} !!!")
                found += 1
            elif chiG >= 6:
                print(f"  K_k-free: m={m} S={S} chi={chiG} omega={alp} pH={pH} dc={dc}")
    print(f"  m={m} symmetric dc hits: {found}")
