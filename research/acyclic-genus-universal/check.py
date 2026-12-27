#!/usr/bin/env python3
"""Random finite tests of Lemma 2: T<kappa> x P with colours (kappa, p mod 3) is properly and acyclically coloured, and the sets i+|p|<=N are closed.
Control: with p mod 2 instead of p mod 3 the colouring must fail."""
import random, sys
def tree(n, k, rng):
    par = [None]; kap = [rng.randrange(k + 1)]
    for i in range(1, n): par.append(rng.randrange(max(0, i - 6), i)); kap.append(rng.choice([a for a in range(k + 1) if a != kap[par[i]]]))
    adj = [set() for _ in range(n)]
    for w in range(n):
        seen = {kap[w]}; v = par[w]
        while v is not None:
            if kap[v] not in seen: adj[w].add(v); adj[v].add(w); seen.add(kap[v])
            v = par[v]
    return adj, kap
def run(n, k, m, mod, rng):
    adj, kap = tree(n, k, rng); V = [(i, p) for i in range(n) for p in range(-m, m + 1)]; col = {(i, p): (kap[i], p % mod) for i, p in V}
    nb = {(i, p): [(j, q) for j in adj[i] | {i} for q in (p - 1, p, p + 1) if abs(q) <= m and (j, q) != (i, p)] for i, p in V}
    for v in V:
        if any(col[v] == col[u] for u in nb[v]): return "improper"
    cols = sorted(set(col.values()))
    for a in range(len(cols)):
        for b in range(a):
            two = {cols[a], cols[b]}; W = [v for v in V if col[v] in two]
            def forest(removed, closed):       # union-find; with closed: a component outside meets the set in at most one vertex
                f = {v: v for v in W}
                def find(x):
                    while f[x] != x: f[x] = f[f[x]]; x = f[x]
                    return x
                for v in W:
                    for u in nb[v]:
                        if u < v and u in f and u not in removed and v not in removed:
                            x, y = find(u), find(v)
                            if x == y: return False
                            f[x] = y
                if closed:
                    ends = {}
                    for s in W:
                        if s in removed:
                            for u in nb[s]:
                                if u in f and u not in removed: 
                                    r = find(u)
                                    if r in ends: return False
                                    ends[r] = s
                return True
            if not forest(set(), False): return "cycle"
            for N in range(1, n + m, 3):
                if not forest({(i, p) for i, p in W if i + 1 + abs(p) <= N}, True): return f"Q_{N} not closed"
    return "ok"
rng = random.Random(1); res = [run(rng.randrange(5, 15), rng.randrange(1, 7), rng.randrange(2, 5), 3, rng) for _ in range(60)]
print("mod 3:", {r: res.count(r) for r in set(res)}); assert set(res) == {"ok"}
res = [run(12, 3, 4, 2, rng) for _ in range(20)]; print("control mod 2:", {r: res.count(r) for r in set(res)}); assert "ok" not in res
