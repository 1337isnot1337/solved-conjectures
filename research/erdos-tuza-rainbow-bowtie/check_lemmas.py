"""Exact verification of the two finite lemmas in DISJOINT.md from lemmas.json. Standard library, rational arithmetic, no solver.

Setting.  Classes h with halves + and -.  Two points in halves e,f of classes h != k have the color with letter lam[h][k] and
sign kap[h][k]*e*f (sign + = capital, colors 3,4,5).  In one class the sign is e*f and the letter is one of inner[h].
A cell '0+4' is: class 0, half +, joined to the extra point w by color 4.  A name 's3' is the slack 1/3 - size(class 3).
Unknowns are the nonnegative weights x of the cells and slacks.  A cell is present when its weight is positive.
"""
import itertools, json, sys
from fractions import Fraction as Q
def need(ok, what):
    if not ok: sys.exit("FAILED: " + what)
LETTERS = "abc"; q6 = "abccab bccaab ccabba cabcba aabbcc bbaacc".split()
def v4(full, n=4):
    return dict(lam=[[None if g == h else (g ^ h)-1 for h in range(n)] for g in range(n)], kap=[[1 if g == h else -1 for h in range(n)] for g in range(n)],
                inner=[[m for m in range(3) if (h ^ (m+1)) not in full] for h in range(n)], size={h: Q(1, 3) for h in full}, slack=[h for h in range(n) if h not in full])
def six():
    lam = [[None if i == j else LETTERS.index(q6[i][j]) for j in range(6)] for i in range(6)]
    for row in itertools.product((1, -1), repeat=10):      # the sign pattern, first row +
        k = [[1]*6 for _ in range(6)]
        for (i, j), x in zip(itertools.combinations(range(1, 6), 2), row): k[i][j] = k[j][i] = x
        if all(k[a][b]*k[a][c]*k[b][c] == {1: k[a][b]*k[a][c]*k[b][c], 2: 1, 3: -1}[len({lam[a][b], lam[a][c], lam[b][c]})] for a, b, c in itertools.combinations(range(6), 3)): break
    else: need(False, "signs")
    inner = [[m for m in range(3) if sum(lam[i][j] == m for j in range(6) if j != i) < 2] for i in range(6)]
    need(all(len(x) == 1 for x in inner), "inner letters"); return dict(lam=lam, kap=k, inner=inner, size={h: Q(1, 6) for h in range(6)}, slack=[])
CASES = {"V4-I": v4((0, 1, 2), 3), "V4-II": v4((1, 2)), "V4-III1": v4((0,)), "V4-III0": v4(()), "Q6": six()}
ALL = frozenset(range(6))
def color(l, s): return l + (3 if s > 0 else 0)

class Problem:
    def __init__(self, q, kind, e):
        self.n = n = len(q["lam"]); self.q = q
        self.cells = [(h, f, c) for h in range(n) for f in (1, -1) for c in range(6)]; nm = lambda x: "%d%s%d" % (x[0], "+" if x[1] > 0 else "-", x[2]); self.names = [nm(x) for x in self.cells] + ["s%d" % h for h in q["slack"]]
        # palettes realized with positive density at the points of class h, using at least two classes
        edge = lambda h, f, k, g: [(m, f*g) for m in q["inner"][h]] if h == k else [(q["lam"][h][k], q["kap"][h][k]*f*g)]
        self.P = [set() for _ in range(n)]
        for h, k, l in itertools.product(range(n), repeat=3):
            if h == k == l: continue
            for f, g in itertools.product((1, -1), repeat=2):
                for a in edge(h, 1, k, f):
                    for b in edge(h, 1, l, g):
                        for c in edge(k, f, l, g):
                            p = frozenset(color(*x) for x in (a, b, c))
                            if len(p) == 3: self.P[h].add(p)
        # equations: halves of a class have equal weight, each color has weight 1/6, class sizes
        self.rows = [({nm(x): x[1] for x in self.cells if x[0] == h}, Q(0)) for h in range(n)]
        for l in range(3):
            for c in (l+3, l): self.rows.append(({nm(x): 1 for x in self.cells if x[2] == c}, Q(1, 6)))
        for h in range(n):
            r = {nm(x): 1 for x in self.cells if x[0] == h}
            if h in q["slack"]: r["s%d" % h] = 1
            self.rows.append((r, q["size"].get(h, Q(1, 3))))
        clash = lambda p, holders: len(p) == 3 and any((ALL - p) in self.P[h] for h in holders)
        self.clash = clash; self.conflict = {x: set() for x in self.names}; self.palettes = {}; self.after = {x: [] for x in self.names}
        # triangles w,y,z with y,z in two cells
        for x, y in itertools.combinations_with_replacement(self.cells, 2):
            if x[0] != y[0] or len(q["inner"][x[0]]) == 1:
                l, s = edge(x[0], x[1], y[0], y[1])[0]; p = frozenset((x[2], y[2], color(l, s)))
                if clash(p, (x[0], y[0])): self.conflict[nm(x)].add(nm(y)); self.conflict[nm(y)].add(nm(x))
                elif len(p) == 3: self.palettes.setdefault(p, []).append({nm(x), nm(y)})
            elif all(clash(frozenset((x[2], y[2], color(m, x[1]*y[1]))), (x[0],)) for m in q["inner"][x[0]]): self.conflict[nm(x)].add(nm(y)); self.conflict[nm(y)].add(nm(x))
        # a present point y reaches both halves of its class by every inner letter, without a forbidden palette
        for x in self.cells:
            for m in q["inner"][x[0]]:
                for f in (1, -1): self.after[nm(x)].append(frozenset(nm(y) for y in self.cells if y[0] == x[0] and y[1] == f and not clash(frozenset((x[2], y[2], color(m, x[1]*f))), (x[0],))))
        self.absent0 = set(); self.required0 = [frozenset(nm(x) for x in self.cells if x[0] == h) for h in range(n)] + [frozenset(["s%d" % h]) for h in q["slack"]]
        sign = lambda x: x[1]*(1 if x[2] > 2 else -1)
        if kind == "ext":                      # both relations to class 0 occur
            for t in (1, -1): self.required0.append(frozenset(nm(x) for x in self.cells if x[0] == 0 and sign(x) == t))
        else:                                  # w is related to class 0 by -, yet joined by the capital color e to a typical point u of half + of class 0
            for x in self.cells:
                if x[0] == 0 and sign(x) == 1: self.absent0.add(nm(x)); continue
                ps = [frozenset((e, x[2], color(l, s))) for l, s in edge(0, 1, x[0], x[1])]
                if all(clash(p, (0, x[0])) for p in ps): self.absent0.add(nm(x))
                elif len(ps) == 1 and len(ps[0]) == 3: self.palettes.setdefault(ps[0], []).append({nm(x)})
            for m in q["inner"][0]:
                for f in (1, -1): self.required0.append(frozenset(nm(x) for x in self.cells if x[0] == 0 and x[1] == f and not clash(frozenset((e, x[2], color(m, f))), (0,))))
        for x in self.names:
            if x in self.conflict[x]: self.absent0.add(x)
        self.pairs = [(c, d) for p in self.palettes if 0 in p and (ALL-p) in self.palettes for c in self.palettes[p] for d in self.palettes[ALL-p]]
        self.count = dict(split=0, logic=0, linear=0)
    def close(self, present, absent):
        """consequences of the choices made so far; None when they are contradictory"""
        present, absent = set(present), set(absent)
        while True:
            new = {y for x in present for y in self.conflict[x]} - absent; absent |= new
            req = {r - absent for r in self.required0} | {r - absent for x in present for r in self.after[x]}
            if frozenset() in req or present & absent: return None
            one = {x for r in req if len(r) == 1 for x in r} - present; present |= one
            if any(c <= present and d <= present for c, d in self.pairs): return None
            if not new and not one: return present, absent, req | {frozenset([x]) for x in present}
    def check(self, node, present, absent):
        z = self.close(present, absent)
        if node == "logic": need(z is None, "a leaf without contradiction"); self.count["logic"] += 1; return
        if z is None: self.count["logic"] += 1; return
        present, absent, req = z
        if "cell" in node:
            c = node["cell"]; need(c in self.conflict, "cell name"); self.count["split"] += 1
            self.check(node["present"], present | {c}, absent); self.check(node["absent"], present, absent | {c}); return
        # sum of multipliers*equations bounds a positive combination of required weights above by at most 0
        y = [Q(v) for v in node["y"]]; need(len(y) == len(self.rows), "multiplier count"); w = {}; total = Q(0)
        for l, r in node["use"]:
            l, r = Q(l), frozenset(r); need(l > 0 and any(s <= r for s in req), "a set that is not required"); total += l
            for x in r: w[x] = w.get(x, 0) + l
        need(total > 0 and sum(a*b for a, (_, b) in zip(y, self.rows)) <= 0, "right side")
        for x in self.names:
            if x not in absent: need(sum(a*r.get(x, 0) for a, (r, _) in zip(y, self.rows)) >= w.get(x, 0), "coefficient of " + x)
        self.count["linear"] += 1
if __name__ == "__main__":
    proofs = json.load(open("lemmas.json")); want = [(q, k) for q in CASES for k in ("ext", "flip 3", "flip 4", "flip 5")]
    need(sorted(proofs) == sorted(q + " " + k for q, k in want), "list of statements")
    for q, k in want:
        P = Problem(CASES[q], k.split()[0], int(k[-1]) if k != "ext" else None); P.check(proofs[q + " " + k], set(), P.absent0); print(q, k, "verified", P.count)
    print("ALL LEMMA CHECKS PASSED")
