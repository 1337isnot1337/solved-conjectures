import random, itertools, time
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np

# Check if ANY K4-free graph H on n=14 vertices with Delta(H)<=6, alpha(H)<=5
# can satisfy: p(H) = 8 and for every non-edge uv, H-{u,v} has a 4K3!
# Wait: let's also check 3-partite H on (5,5,5) (n=15) for p(H)=8, alpha(H)<=6, p(H-{u,v})=8!

def find_all_tris(n, adj):
    tris = []
    for i in range(n):
        mi = adj[i] >> (i + 1)
        j = i + 1
        while mi:
            if mi & 1:
                common = (adj[i] & adj[j]) >> (j + 1)
                k = j + 1
                while common:
                    if common & 1:
                        tris.append((i, j, k))
                    common >>= 1
                    k += 1
            mi >>= 1
            j += 1
    return tris

def has_triangle_factor(n, tris, forbidden_mask):
    # exact backtracking to see if V \ forbidden_mask can be partitioned into triangles
    target = ((1 << n) - 1) ^ forbidden_mask
    # filter tris
    valid = []
    v_tris = [[] for _ in range(n)]
    for a, b, c in tris:
        m = (1 << a) | (1 << b) | (1 << c)
        if (m & forbidden_mask) == 0:
            valid.append(m)
            v_tris[a].append(m)
            v_tris[b].append(m)
            v_tris[c].append(m)
    def bt(rem):
        if rem == 0:
            return True
        # pick vertex in rem with fewest covering triangles
        best_v = -1
        best_cnt = 10**9
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            cnt = 0
            for tm in v_tris[v]:
                if (tm & rem) == tm:
                    cnt += 1
            if cnt == 0:
                return False
            if cnt < best_cnt:
                best_cnt = cnt
                best_v = v
                if cnt == 1:
                    break
            m ^= lsb
        for tm in v_tris[best_v]:
            if (tm & rem) == tm:
                if bt(rem ^ tm):
                    return True
        return False
    return bt(target)

# Check random K4-free graphs on n=14 with Delta<=6: how many edges violate "no 4K3 in H-{u,v}" vs non-edges missing 4K3?
rng = random.Random(123)
best_score = 10**9
for trial in range(200):
    # start from 4 disjoint K3 + 2 vertices, add random edges keeping K4-free and Delta<=6
    n = 14
    adj = [0] * n
    def add_e(u, v):
        adj[u] |= (1 << v); adj[v] |= (1 << u)
    # Build random maximal K4-free with Delta<=6
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if adj[u].bit_count() >= 6 or adj[v].bit_count() >= 6:
            continue
        # check if u,v create K4: common neighbors contain an edge
        cm = adj[u] & adj[v]
        has_k4 = False
        m = cm
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            if adj[w] & cm:
                has_k4 = True
                break
            m ^= lsb
        if not has_k4:
            add_e(u, v)
    tris = find_all_tris(n, adj)
    if len(tris) < 10:
        continue
    # count non-edges WITHOUT 4K3 and edges WITH 4K3
    bad_non = 0
    bad_edge = 0
    for u in range(n):
        for v in range(u+1, n):
            hf = has_triangle_factor(n, tris, (1 << u) | (1 << v))
            is_e = (adj[u] >> v) & 1
            if is_e and hf:
                bad_edge += 1
            elif (not is_e) and (not hf):
                bad_non += 1
    if bad_non + bad_edge < best_score:
        best_score = bad_non + bad_edge
        print(f"trial {trial}: |E|={sum(x.bit_count() for x in adj)//2}, #tris={len(tris)}, bad_edge={bad_edge}, bad_non={bad_non}")
