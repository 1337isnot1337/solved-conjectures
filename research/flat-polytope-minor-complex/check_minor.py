#!/usr/bin/env python3
"""Exact checks for PROOF.md (minor complexes of generator-enriched lattices).

Part 1  builds all minors of small examples by repeated deletion and contraction, compares them
        with the pairs (m,H) of Section 1, and recomputes the counts of Theorem 3.
Part 2  classifies the generator-enriched lattices with at most four generators and applies the
        counting test of Lemma 2 to each of them.
Part 3  checks Theorem 4 on every poset with at most four elements: faces of the order polytope
        against the cells of the minor complex.
Part 4  computes the intervals of Theorem 5 and their cd-indices from chain counts.

Standard library only, integer arithmetic only. Usage: python3 -I -B check_minor.py
"""
import sys, time
from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb

def need(ok, *info):
    if not ok: raise SystemExit('FAILED: ' + ' '.join(map(str, info)))

# ---------- lattices: elements 0..N-1, 0 is the bottom, J is the join table
def lattice(names, covers):
    ix = {x: i for i, x in enumerate(names.split())}; N = len(ix)
    le = [[i == j for j in range(N)] for i in range(N)]
    for c in covers.split():
        a, b = c.split('<'); le[ix[a]][ix[b]] = True
    for k, i, j in product(range(N), repeat=3): le[i][j] = le[i][j] or (le[i][k] and le[k][j])
    J = join_table(le); need(J and all(le[0]), 'not a lattice', names)
    return J, ix
def join_table(le):
    N = len(le); J = [[0]*N for _ in range(N)]
    for i, j in product(range(N), repeat=2):
        u = [k for k in range(N) if le[i][k] and le[j][k]]
        m = [k for k in u if all(le[k][l] for l in u)]
        if len(m) != 1: return None
        J[i][j] = m[0]
    return J
def generated(J, z, H):                       # joins of subsets of H, with bottom z
    s = {z}
    for h in H: s |= {J[a][h] for a in s}
    return s
def irreducibles(J):
    out = []
    for g in range(1, len(J)):
        below = [h for h in range(len(J)) if h != g and J[h][g] == g]
        if g not in generated(J, 0, below): out.append(g)
    return out
def upper(J, G): return [{J[m][g] for g in G} - {m} for m in range(len(J))]

# ---------- minors: (bottom, frozenset of generators)
def minors_by_definition(J, G):
    top = (0, frozenset(G)); seen = {top}; todo = [top]
    while todo:
        z, H = todo.pop()
        for g in H:
            for n in ((z, H - {g}), (g, frozenset(J[g][h] for h in H) - {g})):   # delete g, contract g
                if n not in seen: seen.add(n); todo.append(n)
    return seen
def minors_by_pairs(J, G):
    U = upper(J, G)
    return {(m, frozenset(H)) for m in range(len(J)) for k in range(len(U[m])+1) for H in combinations(sorted(U[m]), k)}
def below(J, x):                              # all minors of x, including x
    m, H = x; out = set()
    for a in generated(J, m, H):
        V = sorted({J[a][h] for h in H} - {a})
        out |= {(a, frozenset(K)) for k in range(len(V)+1) for K in combinations(V, k)}
    return out

# ---------- the counting test
def counting(J, G):
    """(quadrilaterals, size of a largest system of distinct pairs, number of non-adjacent pairs)"""
    N = len(J); U = upper(J, G); adj = {frozenset((m, p)) for m in range(N) for p in U[m]}
    Q = [(m, p, q) for m in range(N) for p, q in combinations(sorted(U[m]), 2) if J[p][q] not in (p, q)]
    opt = [[e for e in (frozenset((p, q)), frozenset((m, J[p][q]))) if e not in adj] for m, p, q in Q]; M = {}
    def augment(i, seen):
        for e in opt[i]:
            if e not in seen:
                seen.add(e)
                if e not in M or augment(M[e], seen): M[e] = i; return True
        return False
    r = sum(augment(i, set()) for i in range(len(Q)))
    return len(Q), r, N*(N-1)//2 - len(adj)

# ---------- cd-index from chain counts
def cd_index(low, rank, R):
    """low[x]: elements strictly below x in a graded poset without its bottom; R: rank of the added top.
    Returns the cd-index of the poset with bottom and top as {word: coefficient}, lowest rank first."""
    r = R - 1; P = {}
    def close(xs, d):                         # ab-polynomial of an element of rank d+1 with these below
        o = [(-1)**bin(i).count('1') for i in range(1 << d)]
        for y in xs:
            q = rank[y]; rest = d - q
            for i, v in enumerate(P[y]):
                for k in range(1 << rest): o[(((i << 1) | 1) << rest) | k] += (-1)**bin(k).count('1') * v
        return o
    for x in sorted(low, key=rank.get): P[x] = close(low[x], rank[x]-1)
    out = {}
    def split(f, r, pre):
        if r == 0:
            if f[0]: out[pre] = f[0]
            return
        h = len(f)//2
        if r == 1: need(f[0] == f[1], 'not a cd-polynomial'); split(f[:1], 0, pre+'c'); return
        q = h//2; f2 = [f[q+i] - f[h+q+i] for i in range(q)]
        need(all(f[i] - f[h+i] == -f2[i] for i in range(q)), 'not a cd-polynomial')
        split([f[i] - (f2[i-q] if i >= q else 0) for i in range(h)], r-1, pre+'c'); split(f2, r-2, pre+'d')
    split(close(list(low), r), r, ''); return out
def cd_minor(J, G):
    cells = minors_by_pairs(J, G); top = (0, frozenset(G)); cells.discard(top)
    return cd_index({x: below(J, x) - {x} for x in cells}, {x: len(x[1])+1 for x in cells}, len(G)+1)
def cd_interval(J, G, x):                     # the interval [x, (L,G)] of the minor poset
    top = (0, frozenset(G)); r0 = len(x[1])+1
    up = {y for y in minors_by_pairs(J, G) if y not in (x, top) and x in below(J, y)}
    low = {y: (below(J, y) & up) - {y} for y in up}
    rank = {y: len(y[1])+1-r0 for y in up}; f = defaultdict(int)
    for y in up: f[rank[y]] += 1
    return cd_index(low, rank, len(G)+1-r0), f
def cd_boolean(k):
    s = [frozenset(c) for i in range(1, k) for c in combinations(range(k), i)]
    return cd_index({x: {y for y in s if y < x} for x in s}, {x: len(x) for x in s}, k)
def deficit(p, q): return {w: p.get(w, 0) - q.get(w, 0) for w in set(p) | set(q) if p.get(w, 0) < q.get(w, 0)}
def show(p): return ' + '.join((str(k) if k != 1 else '') + w for w, k in sorted(p.items()))

def part1():
    ex = {'L1': ('0 a b c 1', '0<a a<b a<c b<1 c<1', 'a b c 1', (2, 1, 1)),
          'L2': ('0 a b c d 1', '0<a a<b a<c a<d b<1 c<1 d<1', 'a b c d', (6, 5, 5))}
    for name, (el, cov, gen, want) in ex.items():
        J, ix = lattice(el, cov); G = [ix[g] for g in gen.split()]; N = len(J)
        need(generated(J, 0, G) == set(range(N)), name, 'generators')
        M = minors_by_definition(J, G); need(M == minors_by_pairs(J, G), name, 'minors')
        for x in M: need({y for y in M if y in below(J, x)} == below(J, x) == minors_of(J, x), name, 'order')
        dims = [sum(len(H) == k for _, H in M) for k in range(len(G)+1)]
        need(sum((-1)**k*v for k, v in enumerate(dims)) == 1, name, 'Euler')
        c = counting(J, G); need(c == want, name, c, want)
        vec = {tuple(int(J[g][l] == l) for g in G) for l in range(N)}; need(len(vec) == N, name, 'vertices')
        if name == 'L2': need(G == irreducibles(J), 'L2 is not minimally generated')
        print(f'{name}: cells by dimension {dims}, quadrilaterals {c[0]}, non-adjacent pairs {c[2]}, distinct choices at most {c[1]}')
    for k in range(3, 8):
        at = [f'b{i}' for i in range(k)]
        J, ix = lattice('0 a ' + ' '.join(at) + ' 1', '0<a ' + ' '.join(f'a<{b} {b}<1' for b in at))
        G = irreducibles(J); c = counting(J, G); need(len(G) == k+1 and c == (k*(k-1), k*(k-1)//2+2, k*(k-1)//2+2), 'family', k, c)
    print('family 0 < a < M_k, k = 3..7: k(k-1) quadrilaterals, k(k-1)/2 + 2 non-adjacent pairs')
def minors_of(J, x):
    z, H = x; seen = {x}; todo = [x]
    while todo:
        z, H = todo.pop()
        for g in H:
            for n in ((z, H - {g}), (g, frozenset(J[g][h] for h in H) - {g})):
                if n not in seen: seen.add(n); todo.append(n)
    return seen

def closure_systems(n):
    full = (1 << n) - 1; subs = sorted(range(1, full), key=lambda s: -bin(s).count('1')); out = []
    def rec(i, F):
        if i == len(subs): out.append(F | {0}); return
        s = subs[i]; forced = any(a & b == s for a, b in combinations(F, 2))
        if not forced: rec(i+1, F)
        rec(i+1, F | {s})
    rec(0, frozenset([full])); return set(out)
def part2():
    want = {1: (1, 1, 1, 0), 2: (3, 2, 2, 0), 3: (35, 10, 9, 0), 4: (2039, 138, 126, 2)}
    for n in range(1, 5):
        perms = [[sum(1 << p[i] for i in range(n) if s >> i & 1) for s in range(1 << n)] for p in permutations(range(n))]
        labelled = 0; types = {}
        for F in closure_systems(n):
            cl = lambda s: min((f for f in F if f & s == s), key=lambda f: bin(f).count('1'))
            g = [cl(1 << i) for i in range(n)]
            if len(set(g)) < n: continue
            labelled += 1; key = min(tuple(sorted(p[s] for s in F)) for p in perms)
            if key in types: continue
            L = sorted(F, key=lambda f: (bin(f).count('1'), f)); ix = {f: i for i, f in enumerate(L)}
            J = [[ix[cl(a | b)] for b in L] for a in L]; G = [ix[x] for x in g]
            types[key] = (len(L), len(irreducibles(J)) == n) + counting(J, G)
        bad = sorted(v for v in types.values() if v[3] < v[2])
        got = (labelled, len(types), sum(v[1] for v in types.values()), len(bad)); need(got == want[n], 'classification', n, got)
        if n == 4: need(bad == [(5, False, 2, 1, 1), (6, True, 6, 5, 5)], bad)
        print(f'{n} generators: {got[0]} labelled, {got[1]} types, {got[2]} minimally generated, {got[3]} excluded by the count')

def rank_of(rows):
    rows = [list(r) for r in rows]; r = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r+1, len(rows)):
            if rows[i][c]: a, b = rows[r][c], rows[i][c]; rows[i] = [a*x - b*y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r
def part3():
    posets = cells = 0
    for n in range(1, 5):
        pr = list(combinations(range(n), 2))
        for bits in product((0, 1), repeat=len(pr)):
            lt = {p for p, b in zip(pr, bits) if b}
            if any((a, c) not in lt for a, b in lt for b2, c in lt if b == b2): continue
            posets += 1
            ideals = [I for k in range(n+1) for I in combinations(range(n), k) if all(a in I for a, b in lt if b in I)]
            ideals = [frozenset(I) for I in ideals]; ix = {I: i for i, I in enumerate(ideals)}
            J = [[ix[a | b] for b in ideals] for a in ideals]
            down = [frozenset([g] + [a for a, b in lt if b == g]) for g in range(n)]; G = [ix[d] for d in down]
            need(sorted(G) == irreducibles(J), 'irreducibles')
            v = [tuple(int(g in I) for g in range(n)) for I in ideals]
            ineq = [(lambda x, g=g: x[g] == 1) for g in range(n)] + [(lambda x, g=g: x[g] == 0) for g in range(n)] \
                 + [(lambda x, a=a, b=b: x[a] == x[b]) for a, b in lt]
            tight = [frozenset(i for i, x in enumerate(v) if t(x)) for t in ineq]
            faces = {frozenset(range(len(v)))}; todo = list(faces)
            while todo:
                f = todo.pop()
                for t in tight:
                    if f & t and f & t not in faces: faces.add(f & t); todo.append(f & t)
            euler = defaultdict(int); carrier = {}
            for f in faces:
                pts = [v[i] for i in f]; x = [sum(c) for c in zip(*pts)]; s = len(pts)      # s times the barycentre
                I = frozenset(g for g in range(n) if x[g] == s)
                H = [h for h in range(n) if 0 < x[h] < s and all(x[b] < x[h] for a, b in lt if a == h)]
                m = ix[I]; carrier[f] = (m, frozenset(J[m][G[h]] for h in H))
                need(len(carrier[f][1]) == len(H), 'generators of a contraction')
                euler[carrier[f]] += (-1)**(rank_of([[a-b for a, b in zip(p, pts[0])] for p in pts[1:]]))
            M = minors_by_definition(J, G); need(set(euler) == M, 'cells', lt)
            need(all(euler[m, H] == (-1)**len(H) for m, H in M), 'Euler number of an open cell', lt)
            for c in M:                                   # a closed cell is the union of the faces on its vertices
                lo = below(J, c); V = generated(J, c[0], c[1])
                need({f for f in faces if carrier[f] in lo} == {f for f in faces if f <= V}, 'closed cell', lt, c)
            cells += len(M)
    print(f'order polytopes: {posets} posets with at most 4 elements, {cells} cells, all unions of faces')

def small_lattices(N):                        # G = L minus bottom; elements in a linear extension
    mid = range(1, N-1); pr = list(combinations(mid, 2))
    for bits in product((0, 1), repeat=len(pr)):
        lt = {p for p, b in zip(pr, bits) if b}
        le = [[i == j or i == 0 or j == N-1 or (i, j) in lt for j in range(N)] for i in range(N)]
        if any(le[i][k] and le[k][j] and not le[i][j] for i, j, k in product(range(N), repeat=3)): continue
        J = join_table(le)
        if J: yield J
def part4():
    count = 0
    for N in range(3, 6):
        for J in small_lattices(N):
            for c in range(1, N-1):
                if all(J[c][x] in (c, N-1) for x in range(N)):
                    p, _ = cd_interval(J, range(1, N), (c, frozenset([N-1]))); count += 1
                    need(not deficit(p, cd_boolean(N-2)), 'smaller example', J, c)
    print(f'at most 4 generators: {count} pairs (labelled lattice, coatom), interval always above the Boolean algebra')
    for k, l in ((2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1)):
        at = [f'a{i}' for i in range(k)]; co = [f'c{i}' for i in range(l)]; n = k + l + 2
        J, ix = lattice('0 ' + ' '.join(at) + ' w ' + ' '.join(co) + ' 1',
                        ' '.join(f'0<{x} {x}<w' for x in at) + ' ' + ' '.join(f'w<{x} {x}<1' for x in co))
        G = range(1, n+1); B = cd_boolean(n-1); need(len(J) == n+1, 'size')
        for c in co:
            p, f = cd_interval(J, G, (ix[c], frozenset([ix['1']]))); t = deficit(p, B)
            need(t and f[n-1-l] == comb(n-1, l) - 1, 'family', k, l, c)
            need(all(f[n-1-i] >= comb(n-1, i) for i in range(1, l)), 'smaller corank', k, l)
        print(f'L({k},{l}): n = {n}, corank {l}: {f[n-1-l]} elements, Boolean algebra {comb(n-1, l)}, cd deficits {len(t)}')
        if n <= 7 and k == l+1: print('   interval', show(p)); print('   Boolean ', show(B)); print('   deficits', t)
        if n <= 7:
            at = [f'a{i}' for i in range(n-1)]
            A, _ = lattice('0 ' + ' '.join(at) + ' 1', ' '.join(f'0<{x} {x}<1' for x in at))
            need(not deficit(cd_minor(J, G), cd_minor(A, G)), 'Conjecture 6.4', k, l)
    print('the bound of Conjecture 6.4 holds for the examples with n <= 7')

if __name__ == '__main__':
    for f in (part1, part2, part3, part4):
        t = time.time(); f(); print(f'  [{f.__name__} {time.time()-t:.1f} s]', flush=True)
    print('ALL CHECKS PASSED')
