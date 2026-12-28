"""Checks every counting step of Lemma 2 on random graphs with a tree decomposition.
Usage: python3 check.py [INSTANCES] [SEED]   (standard library only)
A wrong value stops the program with an error, also under python3 -O. Two controls use bounds that are too small and must fail."""
import random, sys
class CheckFailed(Exception): pass
def need(c, what):
    if not c: raise CheckFailed(what)
def mis(adj, S):
    """a maximum independent set inside the bit mask S"""
    if not S: return 0
    best = S & -S; v = best.bit_length() - 1
    # vertex of maximum degree in S
    m, w = -1, None; T = S
    while T:
        b = T & -T; x = b.bit_length() - 1; T ^= b; d = (adj[x] & S).bit_count()
        if d > m: m, w = d, x
    if m == 0: return S
    if m == 1:
        r = 0; T = S
        while T:
            b = T & -T; x = b.bit_length() - 1; r |= b; T &= ~(b | adj[x])
        return r
    a = mis(adj, S & ~(1 << w)); c = (1 << w) | mis(adj, S & ~(1 << w | adj[w]))
    return a if a.bit_count() >= c.bit_count() else c
def instance(r):
    N = r.randint(3, 40); shape = r.random()
    par = [-1] + [r.randrange(max(0, i - (1 if shape < .3 else 3 if shape < .6 else i)), i) for i in range(1, N)]
    kids = [[] for _ in range(N)]
    for i in range(1, N): kids[par[i]].append(i)
    n = r.randint(4, 34); sub = []
    for _ in range(n):
        s = {r.randrange(N)}; size = r.choice((1, 2, 3, 6, 12, 25))
        for _ in range(size):
            x = r.choice(sorted(s)); y = r.choice(kids[x] + ([par[x]] if x else []) or [x]); s.add(y)
        sub.append(s)
    p = r.choice((1, 1, .9, .7, .4)); adj = [0] * n
    for i in range(n):
        for j in range(i):
            if sub[i] & sub[j] and r.random() < p: adj[i] |= 1 << j; adj[j] |= 1 << i
    return N, par, kids, n, sub, adj
def check(r, bag_slack=0, exit_factor=1):
    N, par, kids, n, sub, adj = instance(r)
    bag = [sum(1 << u for u in range(n) if b in sub[u]) for b in range(N)]
    k = max(mis(adj, B).bit_count() for B in bag)
    depth = [0] * N
    for i in range(1, N): depth[i] = depth[par[i]] + 1
    top = [min(s, key=lambda x: depth[x]) for s in sub]
    I = mis(adj, (1 << n) - 1); alpha = I.bit_count()
    if r.random() < .5: I &= r.getrandbits(n)
    V = [v for v in range(n) if I >> v & 1]
    if not V: return None
    below = [None] * N
    for b in reversed(range(N)): below[b] = {b}.union(*(below[c] for c in kids[b]))
    tops = {top[v] for v in V}; unclean = {c for c in range(N) if below[c] & tops}
    total = 0; w = [0] * n; e_sum = 0; S = {}
    for v in V:
        Iv = mis(adj, adj[v]); total += Iv.bit_count()
        J = [u for u in range(n) if Iv >> u & 1 and not bag[top[v]] >> u & 1]
        need(len(J) >= Iv.bit_count() - k, "size of J")
        exits = [c for c in range(N) if c not in sub[v] and c and par[c] in sub[v]]
        bad = [c for c in exits if c in unclean]; e_sum += len(bad); s = 0
        for u in J:
            need(top[u] in sub[v] and top[u] != top[v], "top of u")
            if not any(c in sub[u] and par[c] in sub[u] for c in bad): s |= 1 << u; w[u] += 1
        need(len(J) - s.bit_count() <= k * len(bad), "removed elements"); S[v] = s
    need(e_sum <= exit_factor * (k + 1) * len(V), "number of unclean exits")
    for b in range(N): need(sum(w[u] for u in range(n) if bag[b] >> u & 1) <= k * k - bag_slack, "weight of a bag")
    need(sum(w) >= total - (k * k + 2 * k) * len(V), "total weight")
    need(k * k * alpha >= sum(w), "Lemma 1"); need(k * k * alpha >= total - (k * k + 2 * k) * len(V), "Lemma 2")
    return k, sum(w) > 0, e_sum > 0, max(sum(w[u] for u in range(n) if bag[b] >> u & 1) for b in range(N)) / (k * k)
def run(count, seed, **change):
    r = random.Random(seed); c = [0] * 3; m = 0
    while c[0] < count:
        x = check(r, **change)
        if x: c[0] += 1; c[1] += x[1]; c[2] += x[2]; m = max(m, x[3])
    return c, m
def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    c, m = run(count, seed)
    need(c[1] > 0 and c[2] > 0, "the instances do not test the lemma")
    print("instances", c[0], "| positive weight", c[1], "| with unclean exits", c[2], "| largest bag weight / k^2:", round(m, 3))
    for name, change in (("bag weight at most k^2 - 1", {"bag_slack": 1}), ("no unclean exits", {"exit_factor": 0})):
        try: run(count, seed, **change)
        except CheckFailed as e: print("control rejected:", name, "->", e)
        else: raise CheckFailed("control accepted: " + name)
if __name__ == "__main__": main()
