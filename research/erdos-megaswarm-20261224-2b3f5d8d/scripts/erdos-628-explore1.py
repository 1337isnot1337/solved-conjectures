import itertools, random

# Fast exact k-colorability check via bitmask backtracking (DSATUR) for small/medium graphs
def is_k_colorable(n, adj_mask, k):
    # adj_mask[v] is int bitmask of neighbors
    colors = [-1] * n
    # avail[v] is bitmask of available colors (0..k-1)
    full = (1 << k) - 1
    avail = [full] * n
    deg = [adj_mask[v].bit_count() for v in range(n)]
    
    # find a clique to precolor for symmetry breaking
    # greedy max clique
    clique = []
    cands = (1 << n) - 1
    while cands:
        # pick max degree in cands
        best_v = -1
        best_d = -1
        m = cands
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            d = (adj_mask[v] & cands).bit_count()
            if d > best_d:
                best_d = d
                best_v = v
            m ^= lsb
        clique.append(best_v)
        cands &= adj_mask[best_v]
    if len(clique) > k:
        return False
    
    for idx, v in enumerate(clique):
        colors[v] = idx
        bit = 1 << idx
        m = adj_mask[v]
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            avail[u] &= ~bit
            if colors[u] == -1 and avail[u] == 0:
                return False
            m ^= lsb

    uncolored = [v for v in range(n) if colors[v] == -1]
    
    def bt(rem_count, max_used):
        if rem_count == 0:
            return True
        # DSATUR: pick uncolored vertex with smallest avail.bit_count(), tie-break max deg
        best_v = -1
        best_c = k + 1
        best_d = -1
        for v in range(n):
            if colors[v] == -1:
                c = avail[v].bit_count()
                if c == 0:
                    return False
                if c < best_c or (c == best_c and deg[v] > best_d):
                    best_c = c
                    best_d = deg[v]
                    best_v = v
        av = avail[best_v]
        # try colors up to min(k-1, max_used+1)
        limit = min(k - 1, max_used + 1)
        for col in range(limit + 1):
            bit = 1 << col
            if av & bit:
                colors[best_v] = col
                # save modified neighbors
                changed = []
                ok = True
                m = adj_mask[best_v]
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    if colors[u] == -1 and (avail[u] & bit):
                        avail[u] ^= bit
                        changed.append(u)
                        if avail[u] == 0:
                            ok = False
                            break
                    m ^= lsb
                if ok:
                    if bt(rem_count - 1, max(max_used, col)):
                        return True
                for u in changed:
                    avail[u] |= bit
                colors[best_v] = -1
        return False

    return bt(len(uncolored), len(clique) - 1)

def induced_subgraph(adj_mask, subset):
    idx_map = {v: i for i, v in enumerate(subset)}
    sub_mask = 0
    for v in subset:
        sub_mask |= (1 << v)
    m = len(subset)
    new_adj = [0] * m
    for i, v in enumerate(subset):
        nbrs = adj_mask[v] & sub_mask
        nm = 0
        while nbrs:
            lsb = nbrs & -nbrs
            u = lsb.bit_length() - 1
            nm |= (1 << idx_map[u])
            nbrs ^= lsb
        new_adj[i] = nm
    return m, new_adj

def schrijver(n, r):
    verts = []
    for comb in itertools.combinations(range(n), r):
        if all((comb[(i+1)%r] - comb[i]) % n != 1 for i in range(r)):
            verts.append(frozenset(comb))
    N = len(verts)
    adj = [0] * N
    for i in range(N):
        for j in range(i+1, N):
            if verts[i].isdisjoint(verts[j]):
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    return N, adj, verts

# Test SG(8,2) (chi=6, omega=4, 20 verts) for (2,5) and (3,4)
N, adj, verts = schrijver(8, 2)
print(f"SG(8,2): N={N}, 5-col={is_k_colorable(N, adj, 5)}, 6-col={is_k_colorable(N, adj, 6)}")
# Test deleting an edge (2,5)
for i in range(N):
    for j in range(i+1, N):
        if (adj[i] >> j) & 1:
            rem = [v for v in range(N) if v != i and v != j]
            m, sa = induced_subgraph(adj, rem)
            if not is_k_colorable(m, sa, 4):
                print(f"  SG(8,2) is (2,5)-splittable via edge ({i},{j})")
                break
    else:
        continue
    break

# Test SG(9,2) (chi=7, omega=4, 27 verts) for (4,4) and (2,6)
N, adj, verts = schrijver(9, 2)
print(f"SG(9,2): N={N}")
# Find a K4 in SG(9,2) and check complement
found_k4 = False
for i in range(N):
    nbrs = [j for j in range(i+1, N) if (adj[i] >> j) & 1]
    for j, k, l in itertools.combinations(nbrs, 3):
        if ((adj[j] >> k) & 1) and ((adj[j] >> l) & 1) and ((adj[k] >> l) & 1):
            rem = [v for v in range(N) if v not in (i,j,k,l)]
            m, sa = induced_subgraph(adj, rem)
            col3 = is_k_colorable(m, sa, 3)
            print(f"  SG(9,2) - K4 ({i},{j},{k},{l}): 3-col={col3}")
            found_k4 = True
            break
    if found_k4:
        break

# Test random partitions of SG(11,3) (77 verts, chi=7, omega=3) for (4,4)
N, adj, verts = schrijver(11, 3)
print(f"SG(11,3): N={N}")
# Try splitting by parity of sum or half sets
A = [i for i, s in enumerate(verts) if sum(s) % 2 == 0]
B = [i for i, s in enumerate(verts) if sum(s) % 2 == 1]
mA, adjA = induced_subgraph(adj, A)
mB, adjB = induced_subgraph(adj, B)
print(f"  SG(11,3) parity split |A|={mA}, |B|={mB}: A 3-col={is_k_colorable(mA, adjA, 3)}, B 3-col={is_k_colorable(mB, adjB, 3)}")

# Try splitting SG(11,3) by containing 0 vs not containing 0? No, subsets of {0..7} (SG(8,3) is chi=4!)
A = [i for i, s in enumerate(verts) if max(s) <= 7]
B = [i for i in range(N) if i not in set(A)]
mA, adjA = induced_subgraph(adj, A)
mB, adjB = induced_subgraph(adj, B)
print(f"  SG(11,3) max<=7 split |A|={mA}, |B|={mB}: A 3-col={is_k_colorable(mA, adjA, 3)}, B 3-col={is_k_colorable(mB, adjB, 3)}")

# Try random balanced splits of SG(11,3)
random.seed(42)
for trial in range(5):
    perm = list(range(N))
    random.shuffle(perm)
    A, B = perm[:N//2], perm[N//2:]
    mA, adjA = induced_subgraph(adj, A)
    mB, adjB = induced_subgraph(adj, B)
    cA = is_k_colorable(mA, adjA, 3)
    cB = is_k_colorable(mB, adjB, 3)
    print(f"  SG(11,3) rand split {trial}: A 3-col={cA}, B 3-col={cB}")
