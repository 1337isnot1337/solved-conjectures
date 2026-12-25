import itertools, random, sys
sys.path.append('notes/erdos-628')
from explore1 import is_k_colorable, induced_subgraph

def max_clique_at_least(n, adj, k):
    # check if omega(G) >= k
    # simple Bron-Kerbosch / branch-and-bound
    def bk(cands, size):
        if size >= k:
            return True
        if size + cands.bit_count() < k:
            return False
        m = cands
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            cands ^= lsb
            if bk(cands & adj[v], size + 1):
                return True
        return False
    return bk((1 << n) - 1, 0)

def circulant(n, S):
    adj = [0] * n
    for i in range(n):
        for s in S:
            j = (i + s) % n
            if j != i:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    return adj

def check_tihany_quick(n, adj, k, a, b):
    # Assumes chi(G) >= k and omega(G) < k.
    # Quick witness search for (a,b)-split:
    # 1. Try deleting cliques of size a (if a<=4) or odd cycles (if a==3) or edges (if a==2)
    if a == 2:
        for i in range(n):
            m = adj[i] >> (i + 1)
            j = i + 1
            while m:
                if m & 1:
                    rem = [v for v in range(n) if v != i and v != j]
                    rm, ra = induced_subgraph(adj, rem)
                    if not is_k_colorable(rm, ra, b - 1):
                        return True, ('edge', (i, j))
                m >>= 1
                j += 1
        return False, None
    # For a >= 3:
    # First check cliques of size a
    def find_k_clique_split(cands, cur):
        if len(cur) == a:
            rem = [v for v in range(n) if v not in cur]
            rm, ra = induced_subgraph(adj, rem)
            if not is_k_colorable(rm, ra, b - 1):
                return cur
            return None
        if len(cur) + cands.bit_count() < a:
            return None
        m = cands
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            cands ^= lsb
            res = find_k_clique_split(cands & adj[v], cur + [v])
            if res is not None:
                return res
        return None
    res = find_k_clique_split((1 << n) - 1, [])
    if res is not None:
        return True, ('clique', res)
    # Try random balanced / biased splits
    for _ in range(40):
        verts = list(range(n))
        random.shuffle(verts)
        for cut in [n // 2, (n * a) // (a + b), a + 2]:
            if cut <= 0 or cut >= n:
                continue
            A, B = verts[:cut], verts[cut:]
            mA, aA = induced_subgraph(adj, A)
            if not is_k_colorable(mA, aA, a - 1):
                mB, aB = induced_subgraph(adj, B)
                if not is_k_colorable(mB, aB, b - 1):
                    return True, ('rand', len(A))
    return False, None

# Scan ALL circulant graphs on n = 13..21 for k=6 (2,5) and k=7 (4,4) and (2,6)
print("Scanning circulants on n=13..19...")
hits = 0
for n in range(13, 20):
    half = n // 2
    # iterate over subsets S of {1..half}
    for mask in range(1, 1 << half):
        S = [d for d in range(1, half + 1) if (mask >> (d - 1)) & 1]
        # quick degree filter: need deg >= 5 for k=6
        deg = sum(2 if 2*d != n else 1 for d in S)
        if deg < 7:
            continue
        if deg >= n - 2: # complement disconnected or K_n
            continue
        adj = circulant(n, S)
        # Check complement connected? Skip if complement disconnected
        # Quick check: alpha >= 3 (otherwise BKPS theorem proves Tihany!)
        comp = [((1 << n) - 1) ^ adj[v] ^ (1 << v) for v in range(n)]
        if not max_clique_at_least(n, comp, 3):
            continue
        # Find chromatic number (only interested in chi >= 6 and omega < chi)
        if is_k_colorable(n, adj, 5):
            continue
        # chi >= 6
        if not is_k_colorable(n, adj, 6):
            # chi >= 7
            if not is_k_colorable(n, adj, 7):
                continue # skip >=8 for now or handle k=8
            k = 7
        else:
            k = 6
        if max_clique_at_least(n, adj, k):
            continue
        # Test all (a,b) with a+b=k+1, 2<=a<=b
        for a in range(2, (k + 1) // 2 + 1):
            b = k + 1 - a
            if k == 6 and a == 3:
                continue # (3,4) proved
            ok, wit = check_tihany_quick(n, adj, k, a, b)
            if not ok:
                print(f"!!! CANDIDATE n={n} S={S} k={k} (a,b)=({a},{b}) !!!")
                hits += 1
print(f"Done circulant scan n=13..19, hits={hits}")
