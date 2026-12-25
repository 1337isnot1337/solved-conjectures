import numpy as np
from scipy.optimize import minimize
import math, random

def orbit_Dm(params, m, has_center=False):
    # params: list of (r, alpha) pairs. Each gives 2m points: r*exp(i*(2pi*j/m +- alpha))
    # First orbit normalized to r=1
    pts = []
    k_orbits = (len(params) + 1) // 2
    for idx in range(k_orbits):
        if idx == 0:
            r = 1.0
            alpha = params[0]
        else:
            r = abs(params[2*idx - 1])
            alpha = params[2*idx]
        for j in range(m):
            ang1 = 2*math.pi*j/m + alpha
            ang2 = 2*math.pi*j/m - alpha
            pts.append((r*math.cos(ang1), r*math.sin(ang1)))
            pts.append((r*math.cos(ang2), r*math.sin(ang2)))
    if has_center:
        pts.append((0.0, 0.0))
    return np.array(pts)

def orbit_Cm_general(params, m, has_center=False):
    # First point at (1, 0), remaining orbits at (r_i, theta_i)
    pts = [(math.cos(2*math.pi*j/m), math.sin(2*math.pi*j/m)) for j in range(m)]
    for idx in range(0, len(params), 2):
        r = abs(params[idx])
        th = params[idx+1]
        for j in range(m):
            ang = 2*math.pi*j/m + th
            pts.append((r*math.cos(ang), r*math.sin(ang)))
    if has_center:
        pts.append((0.0, 0.0))
    return np.array(pts)

def score_k_distances(pts, k, min_sep=0.05, min_area=0.005):
    n = len(pts)
    diff = pts[:, None, :] - pts[None, :, :]
    d2 = np.sum(diff*diff, axis=-1)
    iu = np.triu_indices(n, 1)
    dists = np.sqrt(np.maximum(d2[iu], 1e-18))
    pen = 0.0
    if np.min(dists) < min_sep:
        pen += 100.0 * (min_sep - np.min(dists))**2
    # Cluster sorted distances into k contiguous groups via fast 1D k-means / DP?
    # Even simpler: sort dists, sum variance of k clusters!
    sd = np.sort(dists)
    # 1D exact k-means DP for M = len(sd) <= 200 is super fast if vectorized,
    # or greedy split at largest k-1 gaps!
    # Wait: largest k-1 gaps is exact ONLY if clusters are well-separated; good enough to drive loss to 0!
    gaps = np.diff(sd)
    if len(gaps) < k - 1:
        return 0.0
    # Top k-1 gap indices
    cuts = np.sort(np.argpartition(gaps, -(k-1))[-(k-1):]) + 1
    starts = np.concatenate(([0], cuts))
    ends = np.concatenate((cuts, [len(sd)]))
    var_sum = 0.0
    for a, b in zip(starts, ends):
        seg = sd[a:b]
        m = np.mean(seg)
        var_sum += np.sum((seg - m)**2)
    # Check min triangle area (collinearity penalty)
    # Vectorized over all triples? For n<=20, C(20,3)=1140, fast!
    return var_sum + pen

def min_tri_area(pts):
    n = len(pts)
    m = 1e9
    for i in range(n):
        x1, y1 = pts[i]
        for j in range(i+1, n):
            dx1, dy1 = pts[j][0] - x1, pts[j][1] - y1
            for k in range(j+1, n):
                a = abs(dx1*(pts[k][1]-y1) - dy1*(pts[k][0]-x1))
                if a < m: m = a
    return m

def count_distinct(pts, tol=1e-4):
    n = len(pts)
    diff = pts[:, None, :] - pts[None, :, :]
    d = np.sqrt(np.maximum(np.sum(diff*diff, axis=-1)[np.triu_indices(n, 1)], 0.0))
    d.sort()
    cnt = 1
    last = d[0]
    for x in d[1:]:
        if x - last > tol * max(1.0, last):
            cnt += 1
            last = x
    return cnt, d[0]

# Test several symmetry families for (n=16, k=7), (n=18, k=8), (n=20, k=9)
families = [
    ("D4_2orb (n=16,k=7)", lambda p: orbit_Dm(p, 4), 3, 7),
    ("C4_4orb (n=16,k=7)", lambda p: orbit_Cm_general(p, 4), 6, 7),
    ("C8_2orb (n=16,k=7)", lambda p: orbit_Cm_general(p, 8), 2, 7),
    ("D3_3orb (n=18,k=8)", lambda p: orbit_Dm(p, 3), 5, 8),
    ("C6_3orb (n=18,k=8)", lambda p: orbit_Cm_general(p, 6), 4, 8),
    ("D5_2orb (n=20,k=9)", lambda p: orbit_Dm(p, 5), 3, 9),
    ("C5_4orb (n=20,k=9)", lambda p: orbit_Cm_general(p, 5), 6, 9),
    ("C5_3orb+O (n=16,k=7)", lambda p: orbit_Cm_general(p, 5, True), 4, 7),
    ("D4_2orb+O (n=17? no)", None, 0, 0),
]

np.random.seed(42)
for name, fn, dim, k in families:
    if fn is None: continue
    best_loss = 1e9
    best_info = None
    for trial in range(120):
        x0 = np.random.uniform(0.15, 1.8, size=dim)
        # angles in (0.05, pi/4)
        res = minimize(lambda x: score_k_distances(fn(x), k), x0, method='Nelder-Mead', options={'maxiter': 800})
        if res.fun < best_loss:
            pts = fn(res.x)
            cd, md = count_distinct(pts, tol=1e-3)
            if md > 0.05:
                ma = min_tri_area(pts)
                if ma > 1e-3:
                    best_loss = res.fun
                    best_info = (res.fun, cd, md, ma, res.x.round(4).tolist())
    print(f"{name}: best={best_info}")
