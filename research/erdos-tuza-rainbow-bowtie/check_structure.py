"""Finite checks for DISJOINT.md. Integer and set arithmetic only, standard library only.

Colors 0..5 have letters a,b,c = color mod 3 and are capital when at least 3.
A pattern on k points lists the colors (or letters) of 01,02,12,03,13,23,...
"""
import itertools, sys
from fractions import Fraction

B = {frozenset(map(int, w)) for w in "012 013 014 023 025 045 124 125 135 234".split()}
def ix(i, j): i, j = min(i, j), max(i, j); return j*(j-1)//2 + i
def sub(z, pts): return tuple(z[ix(pts[a], pts[b])] for b in range(1, len(pts)) for a in range(b))
TRI = [(ix(a, b), ix(a, c), ix(b, c)) for a, b, c in itertools.combinations(range(6), 3)]
HUES = [tuple(h[c % 3] + 3*(c//3) for c in range(6)) for h in itertools.permutations(range(3))]
def need(ok, what):
    if not ok: sys.exit("FAILED: " + what)

# ---------------------------------------------------------------- 1. cuts and the parity law
S3 = [frozenset(s) for s in itertools.combinations(range(6), 3)]
def is_cut(z, S):
    side = [False] + [z[ix(0, v)] not in S for v in range(1, 6)]
    return all((z[ix(a, b)] in S) == (side[a] == side[b]) for a, b in itertools.combinations(range(6), 2))
def breaks(t):
    letters = len({c % 3 for c in t}); capitals = sum(c >= 3 for c in t)
    return letters > 1 and capitals % 2 != (1 if letters == 2 else 0)
lines = [tuple(map(int, w.strip())) for w in open("patterns.txt")]
common, letters6, n_parity = {}, set(), 0
for z0 in lines:
    for t in TRI:
        x = {z0[e] for e in t}; need(len(x) < 3 or frozenset(x) in B, "palette outside B")
    for g in HUES:
        z = tuple(g[c] for c in z0); bad = {tuple(sorted(z[e] for e in t)) for t in TRI}; bad = {t for t in bad if breaks(t)}
        if bad:
            cuts = {S for S in S3 if is_cut(z, S)}
            for t in bad: common[t] = common.get(t, set(S3)) & cuts
        else:
            n_parity += 1; letters6.add(tuple(c % 3 for c in z))
print("six-point patterns", len(lines))
for t in sorted(common):
    need(len(common[t]) >= 1, "no common cut for %s" % (t,)); print("  parity-breaking triangle", t, "always inside a cut with", sorted(map(sorted, common[t])))

# ---------------------------------------------------------------- 2. letter tables
V4 = [[None if g == h else (g ^ h) - 1 for h in range(4)] for g in range(4)]
rd = lambda rows: [["abc".index(x) for x in r] for r in rows]
Q6 = rd("abccab bccaab ccabba cabcba aabbcc bbaacc".split()); Q7 = rd("caabbc acabcb aaccbb bbccaa bcbaca cbbaac".split())
for M in (Q6, Q7): need(all(M[i][j] == M[j][i] for i in range(6) for j in range(6)), "symmetry")
def embeds(L, k, M, inner):
    """is there a map of k points to classes of M with the prescribed letters? inner=None: free inside a class, but no triangle abc there"""
    n = len(M)
    def rec(m):
        i = len(m)
        if i == k: return True
        for h in range(n):
            ok = True
            for j in range(i):
                l = L[ix(j, i)]
                if h != m[j]: ok = l == M[h][m[j]]
                elif inner is not None: ok = l == M[h][h]
                if not ok: break
            if ok and inner is None:
                ok = all(len({L[ix(j, i)], L[ix(q, i)], L[ix(j, q)]}) < 3 for j, q in itertools.combinations([j for j in range(i) if m[j] == h], 2))
            if ok and rec(m + [h]): return True
        return False
    return rec([])
def table(L, M): return any(embeds(tuple(h[x] for x in L), 6, M, 1) for h in itertools.permutations(range(3)))   # letters may be renamed
P5 = list(itertools.permutations(range(5))); P6 = list(itertools.permutations(range(6))); H3 = list(itertools.permutations(range(3)))
def canon6(L): return min(tuple(h[x] for x in sub(L, p)) for p in P6 for h in H3)
def readtable(fn):
    T = {}
    for line in open(fn):
        w = line.split(); F = tuple(map(int, w[0])); W = [list(map(int, x.split(","))) for x in w[1:]]
        need(len(F) == 10 and len(W) == 5 and all(len(x) == 3 and sum(x) == 0 for x in W), "zero sums in " + fn)
        for p in P5:                       # new point a is old point p[a]
            G = sub(F, p)
            for h in H3:
                H = tuple(h[x] for x in G); V = [[0]*3 for _ in range(5)]
                for a in range(5):
                    for l in range(3): V[a][h[l]] = W[p[a]][l]
                need(T.setdefault(H, V) == V, "table not equivariant")
    return T
def score(T, L):
    s = 0
    for v in range(6):
        o = [u for u in range(6) if u != v]; W = T[sub(L, o)]
        s += sum(W[a][L[ix(o[a], v)]] for a in range(5))
    return s
seen, classes = set(), []
for L in sorted(letters6):
    if L in seen: continue
    orb = {tuple(h[x] for x in sub(L, p)) for p in P6 for h in H3}; seen |= orb; classes.append(L)
core6 = tuple(Q6[a][b] for b in range(1, 6) for a in range(b)); core7 = tuple(Q7[a][b] for b in range(1, 6) for a in range(b)); cores = {canon6(core6), canon6(core7)}
T1, T2 = readtable("letters1.txt"), readtable("letters2.txt"); cnt = dict(V4=0, Q6=0, Q7=0, other=0); low1 = low2 = None
for L in classes:
    v, q, r = embeds(L, 6, V4, None), table(L, Q6), table(L, Q7); s1, s2 = score(T1, L), score(T2, L)
    if v or q or r: need(s1 == 0, "first score on a table pattern")
    else: need(s1 > 0, "first score"); low1 = min(s1, low1 or s1)
    if v: need(s2 == 0, "second score on V4")
    elif canon6(L) not in cores and (q or r): need(s2 > 0, "second score"); low2 = min(s2, low2 or s2)
    cnt["V4"] += v; cnt["Q6"] += q and not v; cnt["Q7"] += r and not v and not q; cnt["other"] += not (v or q or r)
print("letter patterns up to symmetry", len(classes), cnt, "least positive scores", low1, low2)

# ---------------------------------------------------------------- 3. from six points to the whole limit
good6 = {}
def ok6(L):
    if L not in good6: good6[L] = embeds(L, 6, V4, None) or table(L, Q6) or table(L, Q7)
    return good6[L]
for name, M, core in (("Q6", Q6, core6), ("Q7", Q7, core7)):
    rows = []
    for w in itertools.product(range(3), repeat=6):
        L7 = core + w
        if all(ok6(sub(L7, [u for u in range(7) if u != d])) for d in range(6)): rows.append(w)
    need(sorted(rows) == sorted(tuple(M[i]) for i in range(6)), name + " twins")
    for i in range(6):
        for j in range(i, 6):
            fit = []
            for x in range(3):
                L8 = core + tuple(M[i]) + tuple(M[j]) + (x,)
                if all(ok6(sub(L8, [u for u in range(8) if u not in d])) for d in itertools.combinations(range(6), 2)): fit.append(x)
            need(fit == [M[i][j]], name + " pairs")
def v4sub(L, k): return embeds(L, k, V4, None)
for q in (4, 3):
    core = tuple(V4[a][b] for b in range(1, q) for a in range(b)); rows = {}
    for w in itertools.product(range(3), repeat=q):
        if v4sub(core + w, q+1):
            g = [g for g in range(4) if all(w[h] == V4[g][h] for h in range(q) if h != g)]; need(len(g) == 1, "V4 twin"); rows[w] = g[0]
    if q == 3: rows = {w: g for w, g in rows.items() if g < 3}   # no four classes with positive density in this case
    for w, g in rows.items():
        for u, h in rows.items():
            if g != h: need([x for x in range(3) if v4sub(core + w + u + (x,), q+2)] == [V4[g][h]], "V4 pairs")
print("local structure determines the class structure")

# ---------------------------------------------------------------- 4. signs, halves, palettes
def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n, d = len(M), Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i]), None)
        if p is None: return 0
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for r in range(i+1, n):
            f = M[r][i]/M[i][i]; M[r] = [x - f*y for x, y in zip(M[r], M[i])]
    return int(d)
def signs(M):
    n = len(M); ed = list(itertools.combinations(range(1, n), 2)); out = []
    for s in itertools.product((1, -1), repeat=len(ed)):
        K = [[1]*n for _ in range(n)]
        for (i, j), x in zip(ed, s): K[i][j] = K[j][i] = x
        if all(law(K, M, t) for t in itertools.combinations(range(n), 3)): out.append(K)
    return out
def law(K, M, t):
    a, b, c = t; l = len({M[a][b], M[a][c], M[b][c]}); return l == 1 or K[a][b]*K[a][c]*K[b][c] == (1 if l == 2 else -1)
kap = {}
for name, M in (("V4 with three classes", [r[:3] for r in V4[:3]]), ("V4", V4), ("Q6", Q6), ("Q7", Q7)):
    K = signs(M); need(len(K) == 1, name + " sign pattern unique up to switching"); K = K[0]; n = len(M); need(det(K) != 0, "nonsingular"); kap[name] = K
    if n == 6:                             # a twin of root i has signs +-K[i], and signs inside and between classes follow
        for i in range(6):
            row = [r for r in itertools.product((1, -1), repeat=6) if all(len({M[i][a], M[i][b], M[a][b]}) == 1 or r[a]*r[b]*K[a][b] == (1 if len({M[i][a], M[i][b], M[a][b]}) == 2 else -1) for a, b in itertools.combinations(range(6), 2))]
            need(sorted(row) == sorted([tuple(K[i]), tuple(-x for x in K[i])]), "twin signs")
            for j in range(6):
                val = {(1 if len({M[i][j], M[i][a], M[j][a]}) == 2 else -1)*K[i][a]*K[j][a] for a in range(6) if len({M[i][j], M[i][a], M[j][a]}) > 1}; need(val == {K[i][j]}, "pair signs")
    print("  signs of", name, "unique up to switching, determinant", det(K))
# class sizes of the six-class tables are forced by the letter degrees: the 0/1 letter matrices determine mu = 1/6
for name, M in (("Q6", Q6), ("Q7", Q7)):
    rows = [[int(M[i][j] == l) for j in range(6)] + [Fraction(1, 3)] for i in range(6) for l in range(3)]; rk = 0
    for c in range(6):
        p = next((r for r in range(rk, len(rows)) if rows[r][c]), None); need(p is not None, name + " sizes")
        rows[rk], rows[p] = rows[p], rows[rk]; rows[rk] = [Fraction(x)/rows[rk][c] for x in rows[rk]]
        rows = [r if k == rk else [x - r[c]*y for x, y in zip(r, rows[rk])] for k, r in enumerate(rows)]; rk += 1
    need(all(rows[k][6] == Fraction(1, 6) for k in range(6)) and all(not any(r) for r in rows[6:]), name + " sizes")
# the second six-class table is a cut
K, T = kap["Q7"], {}
for i, e, j, f in itertools.product(range(6), (1, -1), range(6), (1, -1)): T[(i, e), (j, f)] = Q7[i][j] + 3*(K[i][j]*e*f == 1)
pts = sorted({p for p, _ in T}); cut = [sorted(S) for S in S3 if all((T[x, y] in S) == ((T[pts[0], x] in S) == (T[pts[0], y] in S)) for x in pts for y in pts)]
need(len(cut) >= 1, "Q7 is a cut"); print("  the table Q7 is a cut with colors", cut, "inside")
print("ALL STRUCTURE CHECKS PASSED")
