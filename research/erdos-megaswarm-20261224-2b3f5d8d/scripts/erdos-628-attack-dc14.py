import random, sys, time
sys.path.append('notes/erdos-628')
from explore1 import is_k_colorable, induced_subgraph
from explore2 import max_clique_at_least

def count_bad_edges_dc(n, adj, k):
    # Count edges (u,v) such that G - {u,v} is NOT (k-2)-colorable (i.e. splittable edges!)
    # For a double-critical counterexample, we want bad = 0!
    bad = 0
    for i in range(n):
        m = adj[i] >> (i + 1)
        j = i + 1
        while m:
            if m & 1:
                rem = [v for v in range(n) if v != i and v != j]
                rm, ra = induced_subgraph(adj, rem)
                if not is_k_colorable(rm, ra, k - 2):
                    bad += 1
            m >>= 1
            j += 1
    return bad

# 1. Test simulated annealing on n=14, k=6 (K_6-free, chi=6, delta>=7, minimize splittable edges)
def sa_dc(n, k, steps=300, seed=0):
    rng = random.Random(seed)
    # Start from a random K_k-free maximal graph (dense enough to have chi >= k)
    adj = [0] * n
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    rng.shuffle(pairs)
    for u, v in pairs:
        adj[u] |= (1 << v); adj[v] |= (1 << u)
        if max_clique_at_least(n, adj, k):
            adj[u] ^= (1 << v); adj[v] ^= (1 << u)
    # Check chi
    if is_k_colorable(n, adj, k - 1):
        return None
    if not is_k_colorable(n, adj, k):
        # Remove random edges until chi == k
        es = [(i, j) for i in range(n) for j in range(i+1, n) if (adj[i] >> j) & 1]
        rng.shuffle(es)
        for u, v in es:
            adj[u] ^= (1 << v); adj[v] ^= (1 << u)
            if is_k_colorable(n, adj, k - 1):
                adj[u] |= (1 << v); adj[v] |= (1 << u)
            elif is_k_colorable(n, adj, k):
                break
        if not is_k_colorable(n, adj, k) or is_k_colorable(n, adj, k - 1):
            return None
    best_bad = count_bad_edges_dc(n, adj, k)
    cur_bad = best_bad
    edges_cnt = sum(x.bit_count() for x in adj) // 2
    best_info = (best_bad, edges_cnt, min(x.bit_count() for x in adj))
    for st in range(steps):
        # Try edge removal or edge swap
        u = rng.randrange(n)
        v = rng.randrange(n)
        if u == v: continue
        if u > v: u, v = v, u
        was_edge = (adj[u] >> v) & 1
        if was_edge:
            # try removing edge (u,v)
            adj[u] ^= (1 << v); adj[v] ^= (1 << u)
            if is_k_colorable(n, adj, k - 1):
                adj[u] |= (1 << v); adj[v] |= (1 << u)
                continue
        else:
            # try adding edge (u,v)
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            if max_clique_at_least(n, adj, k) or not is_k_colorable(n, adj, k):
                adj[u] ^= (1 << v); adj[v] ^= (1 << u)
                continue
        nb = count_bad_edges_dc(n, adj, k)
        if nb <= cur_bad or rng.random() < 0.05:
            cur_bad = nb
            if nb < best_bad:
                best_bad = nb
                edges_cnt = sum(x.bit_count() for x in adj) // 2
                best_info = (best_bad, edges_cnt, min(x.bit_count() for x in adj))
                if best_bad == 0:
                    return ('FOUND', adj)
        else:
            # revert
            adj[u] ^= (1 << v); adj[v] ^= (1 << u)
    return best_info

t0 = time.time()
for n, k in [(14, 6), (15, 6), (14, 7), (15, 7)]:
    results = []
    for seed in range(15):
        r = sa_dc(n, k, steps=120, seed=seed)
        if r is not None:
            results.append(r)
            if isinstance(r, tuple) and r[0] == 'FOUND':
                print(f"!!! COUNTEREXAMPLE FOUND n={n} k={k} seed={seed} !!!")
                print(r[1])
                break
    results.sort()
    print(f"n={n}, k={k}: {len(results)} valid starts, best (bad_edges, |E|, delta) = {results[:5]} ({time.time()-t0:.1f}s)")
