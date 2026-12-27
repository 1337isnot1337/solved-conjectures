"""Tests the encodings of PROOF.md on random families of piecewise linear curves.

Curves have integer heights at integer x, so all comparisons are exact. End points often
have equal x-coordinates and curves often touch. usage: encode.py SEED SECONDS
"""
import random, sys, time
from math import log2, floor

def sign(a): return (a > 0) - (a < 0)

class Curve:
    def __init__(s, x0, ys): s.x0, s.x1, s.ys = x0, x0 + len(ys) - 1, ys
    def __call__(s, x): return s.ys[x - s.x0]

def common(f, g):
    """number of common points (99 for a common segment)"""
    a, b = max(f.x0, g.x0), min(f.x1, g.x1)
    if a > b: return 0
    d = [f(x) - g(x) for x in range(a, b + 1)]
    if any(u == v == 0 for u, v in zip(d, d[1:])): return 99
    return sum(u == 0 for u in d) + sum(u * v < 0 for u, v in zip(d, d[1:]))

def rand_curve(rng, M, H, steps):
    L = rng.choice([1, 2, 3, 5, 8, 13, M])
    L = min(L, M); x0 = rng.randint(0, M - L); y = rng.randint(0, H); s = rng.choice(steps); ys = [y]
    for _ in range(L):
        if rng.random() < .3: s = rng.choice(steps)
        y += s; ys.append(y)
    return Curve(x0, ys)

def chains(X, less):
    """minimum partition of a finite partial order into chains (bipartite matching)"""
    X = list(X); succ, pred = {}, {}
    def aug(a, seen):
        for b in X:
            if b not in seen and less(a, b):
                seen.add(b)
                if b not in pred or aug(pred[b], seen): succ[a] = b; pred[b] = a; return True
        return False
    for a in X: aug(a, set())
    out = []
    for a in X:
        if a not in pred:
            c = [a]
            while c[-1] in succ: c.append(succ[c[-1]])
            out.append(c)
    return out

def maxclique(adj, V):
    best = 0
    def go(c, P):
        nonlocal best
        best = max(best, c)
        P = list(P)
        while P and c + len(P) > best:
            v = P.pop(); go(c + 1, [u for u in P if u in adj[v]])
    go(0, V); return best

class Tree:
    def __init__(s, F, rng):
        n = len(F); ends = [(f.x0, 0, rng.random(), g) for g, f in enumerate(F)] + [(f.x1, 1, rng.random(), g) for g, f in enumerate(F)]
        ends.sort(); s.F, s.n = F, n; s.l, s.r = [0] * n, [0] * n; s.x = [None]; s.own = [None]
        for i, (x, side, _, g) in enumerate(ends, 1):
            (s.r if side else s.l)[g] = i; s.x.append(x); s.own.append(g)
        s.h = 0
        while 2 ** s.h < 2 * n: s.h += 1
        s.N = 2 ** s.h; s.x += [s.x[2 * n]] * (s.N + 1 - 2 * n)
        s.levels = [[(k * (s.N >> d) + 1, (k + 1) * (s.N >> d)) for k in range(2 ** d)] for d in range(s.h + 1)]
    def R(s, w): return s.x[w[0]], s.x[w[1] + 1]
    def S(s, w): return {g for g in range(s.n) if s.l[g] < w[0] and s.r[g] > w[1]}
    def P(s, w): return {g for g in range(s.n) if w[0] <= s.l[g] <= w[1] or w[0] <= s.r[g] <= w[1]}
    def kids(s, w): m = (w[0] + w[1]) // 2; return (w[0], m), (m + 1, w[1])
    def span(s, w, *gs):
        a, b = s.R(w)
        for g in gs: a, b = max(a, s.F[g].x0), min(b, s.F[g].x1)
        return range(a, b + 1)

def H(T, w, a, SB): return {b for b in SB if any(T.F[b](x) <= T.F[a](x) for x in T.span(w, a, b))}

def half_code(T, A, B, posA, posB):
    """decodes the relation (2.1) from the items (a)-(d); returns it, the bits and the largest ratio"""
    out, bits = {}, 0
    S = {w: T.S(w) for lev in T.levels for w in lev}; P = {w: T.P(w) for w in S}
    root = T.levels[0][0]; assert not S[root]
    e, Nn, G, Pi = {}, {(root, a): set() for a in A}, {(root, a): set() for a in A}, {root: []}
    known = {}
    for lev in T.levels[:-1]:
        for u in lev:
            SBu = S[u] & B
            for a in P[u] & A:
                vis = [v for v in T.kids(u) if a in P[v] | S[v]]; assert vis
                Hu = H(T, u, a, SBu)
                good = [v for v in vis if H(T, v, a, S[v] & B) & SBu == Hu]; assert good      # (2.2)
                e[u, a] = good[0]; bits += 1
            for v in T.kids(u):
                SB = sorted(S[v] & B, key=posB.get); CB = (S[v] - S[u]) & B; CA = (S[v] - S[u]) & A
                # (a)
                sizes = [len(H(T, v, a, SB) & CB) for a in sorted(CA, key=posA.get)]
                assert sizes == sorted(sizes); bits += len(CA) + len(CB)
                for a in CA: out[v, a] = set(sorted(CB, key=posB.get)[:len(H(T, v, a, SB) & CB)])
                # (c)
                blk = {b: q for q, Q in enumerate(Pi[u]) for b in Q}; new = []
                for b in SB:
                    if new and b not in CB and new[-1][-1] not in CB and blk[b] == blk[new[-1][-1]]: new[-1].append(b)
                    else: new.append([b])
                assert len(new) <= len(Pi[u]) + 2 * len(CB); bits += len(new)
                tops = set()
                for a in P[v] & A:
                    Nn[v, a] = set(CB) | (Nn[u, a] if e[u, a] == v else set())
                    Ha = H(T, v, a, SB) & Nn[v, a]; G[v, a] = set()
                    if Ha:
                        star = max(Ha, key=posB.get); q = next(i for i, Q in enumerate(new) if star in Q)
                        G[v, a] = {b for Q in new[:q + 1] for b in Q}; tops.add(q)
                    assert G[v, a] & Nn[v, a] == Ha                                             # (2.4)
                Pi[v] = []; cur = []
                for i, Q in enumerate(new):
                    cur = cur + Q
                    if i in tops: Pi[v].append(cur); cur = []
                if cur: Pi[v].append(cur)
                assert len(Pi[v]) <= len(P[v] & A) + 1
                # (d), divergence
                D = sorted((a for a in CA if e[u, a] == v), key=posA.get); last = 0
                for a in D:
                    Hv = H(T, v, a, SB); g = sum(1 for Q in Pi[u] if Hv & set(Q)); assert g >= last; last = g
                    bit = g > 0 and set(Pi[u][g - 1]) <= G[u, a]
                    dec = {b for Q in Pi[u][:max(g - 1, 0)] for b in Q} | (set(Pi[u][g - 1]) if bit else set())
                    assert dec & Nn[u, a] == Hv & Nn[u, a]; known[v, a] = dec & Nn[u, a]
                bits += 2 * len(D) + len(Pi[u])
    for w in T.levels[-1]:
        for a in P[w] & A: known[w, a] = G[w, a] & Nn[w, a]; bits += 2
    for lev in T.levels[1:]:
        for v in lev:
            for a in P[v] & A:
                u = v
                while a in P[u] and u[0] != u[1]: u = e[u, a]
                out[v, a] = known[u, a] & (S[v] - S[(lambda s: ((v[0] - 1) // s * s + 1, (v[0] - 1) // s * s + s))(2 * (v[1] - v[0] + 1))]) & B
    return out, bits

def flip(F): return [Curve(f.x0, [-y for y in f.ys]) for f in F]

def order(F, X):
    X = list(X); below = lambda a, b: a != b and max(F[a].x0, F[b].x0) <= min(F[a].x1, F[b].x1) and F[a](max(F[a].x0, F[b].x0)) < F[b](max(F[a].x0, F[b].x0))
    res = []
    while X:
        m = next(a for a in X if not any(below(b, a) for b in X)); res.append(m); X.remove(m)   # no cycles
    return {a: i for i, a in enumerate(res)}

def test_A(rng):
    M = rng.choice([6, 12, 24]); Hh = rng.choice([6, 12, 30]); F, cls = [], []; tgt = rng.choice([8, 16, 30, 45])
    for _ in range(900):
        f = rand_curve(rng, M, Hh, [-2, -1, 0, 0, 1, 2]); c = rng.randint(0, 1)
        if all(common(f, g) == 0 for g, d in zip(F, cls) if d == c): F.append(f); cls.append(c)
        if len(F) == tgt: break
    n = len(F); A = {i for i in range(n) if cls[i] == 0}; B = set(range(n)) - A
    pos = {**order(F, A), **order(F, B)}; neg = {a: -p for a, p in pos.items()}
    T = Tree(F, rng); T2 = Tree(F, rng); T2.__dict__.update(T.__dict__); T2.F = flip(F)
    E, bits = set(), 0
    for X, Y in ((A, B), (B, A)):
        lo, b1 = half_code(T, X, Y, pos, pos); hi, b2 = half_code(T2, X, Y, neg, neg); bits += b1 + b2
        for key in lo:
            for b in lo[key] & hi[key]: E.add(frozenset((key[1], b)))
    true = {frozenset((a, b)) for a in A for b in B if common(F[a], F[b])}
    assert E == true, (len(E), len(true))
    return n, len(true), bits / (n * log2(2 * n))

def test_B(rng):
    k = rng.choice([2, 3, 4, 6]); M = rng.choice([6, 12, 24]); Hh = rng.choice([6, 12, 25]); F = []; adj = []; tgt = rng.choice([10, 20, 35])
    for _ in range(1500):
        f = rand_curve(rng, M, Hh, [-2, -1, -1, 0, 0, 1, 1, 2]); c = [common(f, g) for g in F]
        if max(c, default=0) > 1: continue
        nb = {i for i, u in enumerate(c) if u}
        if maxclique(adj, nb) + 1 > k: continue
        for i in nb: adj[i].add(len(F))
        F.append(f); adj.append(nb)
        if len(F) == tgt: break
    n = len(F); T = Tree(F, rng); t = floor(log2(2 * k)); assert k < 2 ** t <= 2 * k
    S = {w: T.S(w) for lev in T.levels for w in lev}; P = {w: T.P(w) for w in S}
    par = {v: u for lev in T.levels[:-1] for u in lev for v in T.kids(u)}
    less = lambda w: lambda a, b: a != b and all(F[a](x) < F[b](x) for x in T.span(w))
    below = lambda d, i: F[d](T.x[i]) < (F[T.own[i]].ys[0] if T.l[T.own[i]] == i else F[T.own[i]].ys[-1])
    Tw, rho = {T.levels[0][0]: []}, {T.levels[0][0]: {}}; up = {}; ratio = 0
    for depth, lev in enumerate(T.levels[1:], 1):
        for v in lev:
            u = par[v]; pts = [i for i in range(v[0], v[1] + 1) if i <= 2 * n]; new, keep = [], {}
            for c in Tw[u]:
                kept = []
                for q, d in enumerate(c):
                    if q == 0 or any(below(c[q - 1], i) and not below(d, i) for i in pts): kept.append(d)
                    keep[d] = kept[-1]
                assert len(kept) <= v[1] - v[0] + 2; new.append(kept)
            C = S[v] - S[u]; cc = chains(C, less(v)); assert len(cc) <= k; new += cc
            rho[v] = {**{d: d for d in C}, **{d: keep[rho[u][d]] for d in S[u]}}; assert set(rho[v]) == S[v]
            for d in S[v]: assert all(below(d, i) == below(rho[v][d], i) for i in pts)           # (3.1)
            size = sum(map(len, new)); assert size <= 4 * k * (v[1] - v[0] + 1) and len(new) <= k * (t + 1)   # (3.2)
            ratio = max(ratio, size / (4 * k * (v[1] - v[0] + 1)))
            for c in new: assert all(less(v)(a, b) for a, b in zip(c, c[1:]))
            if depth % t == 0: new = chains([d for c in new for d in c], less(v)); assert len(new) <= k
            Tw[v] = new
    for i in range(1, 2 * n + 1):
        for d in S[(i, i)]: up[d, i] = below(rho[(i, i)][d], i)
    E, al, touch = set(), {}, 0
    for g in range(n):
        for d in range(g):
            a, b = max(T.l[g], T.l[d]), min(T.r[g], T.r[d]); assert (a < b) == (max(F[g].x0, F[d].x0) <= min(F[g].x1, F[d].x1))
            if a > b: continue
            U = []
            for i in (a, b): o = T.own[i]; q = d if o == g else g; U.append(o if up[q, i] else q)
            if U[0] != U[1]: E.add(frozenset((g, d)))
            else: al[g + d - U[0], U[0]] = 1                                                     # lower, upper
    for sgn in (1, -1):
        L = lambda a, b: ((a, b) if sgn == 1 else (b, a)) in al
        for v in par:
            X = sorted(S[v]); clo = {a: {b for b in X if L(a, b)} | {a} for a in X}
            for m in X:
                for a in X:
                    if m in clo[a]: clo[a] |= clo[m]
            cls = {a: min(b for b in X if b in clo[a] and a in clo[b]) for a in X}
            ch = chains(set(cls.values()), lambda a, b: a != b and b in clo[a]); assert len(ch) <= k
            for g in P[v] | (S[v] - S[par[v]]):
                tot = 0
                for c in ch:
                    lst = [d for r in c for d in X if cls[d] == r and d != g and L(g, d)]
                    hit = [any(F[g](x) == F[d](x) for x in T.span(v, g)) or any((F[g](x) - F[d](x)) * (F[g](x + 1) - F[d](x + 1)) < 0 for x in list(T.span(v, g))[:-1]) for d in lst]
                    a = sum(hit); assert hit == [True] * a + [False] * (len(hit) - a); tot += a  # prefix
                    for d in lst[:a]: E.add(frozenset((g, d))); touch += 1
                assert tot <= k - 1
    true = {frozenset((i, j)) for i in range(n) for j in adj[i]}
    assert E == true, (len(E), len(true))
    return n, len(true), ratio, touch

if __name__ == '__main__':
    seed, secs = int(sys.argv[1]), float(sys.argv[2]); rng = random.Random(seed)
    for name, f in (('A', test_A), ('B', test_B)):
        t0, res = time.time(), []
        while time.time() - t0 < secs / 2: res.append(f(rng))
        print(name, 'families', len(res), 'curves up to', max(r[0] for r in res), 'edges', sum(r[1] for r in res), 'max ratio %.2f' % max(r[2] for r in res), *(['contacts found', sum(r[3] for r in res)] if name == 'B' else []))
