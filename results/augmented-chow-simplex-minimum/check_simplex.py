#!/usr/bin/env python3
"""Exact checks for PROOF.md (the simplex minimises the lifted toric g-numbers and
the gamma-coefficients of the augmented Chow polynomials among polytopes).

Part 1  tests the word identities (1.2), (1.3), (2.1), (2.2), (5.1) and (5.2) on every
        cd-word up to a given degree. They are proved in PROOF.md; this guards against slips.
Part 2  builds face lattices of polytopes from vertex-facet incidences and tests, for chosen
        vertices, the local h-polynomials (symmetric, unimodal), (3.2), (4.2), the signs
        in Lemma 6, the exact decomposition of Section 6 and the final inequality.
Part 3  computes the left augmented Chow polynomial of these polytopes from its definition,
        compares its gamma-coefficients with formula (13) of arXiv 2609.22078 and with the simplex.

Standard library only, integer arithmetic only. Usage: python3 -I -B check_simplex.py [--long]
"""
import random, sys, time
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb

def need(ok, *info):
    if not ok: raise SystemExit('FAILED: ' + ' '.join(map(str, info)))

# ---------- cd-polynomials: {word: coefficient}, words in the letters c (degree 1), d (degree 2)
def deg(w): return len(w) + w.count('d')
@lru_cache(None)
def words(n):
    if n < 0: return ()
    if n == 0: return ('',)
    return tuple(w + 'c' for w in words(n - 1)) + tuple(w + 'd' for w in words(n - 2))
def add(a, b, k=1):
    o = dict(a)
    for w, c in b.items():
        o[w] = o.get(w, 0) + k * c
        if not o[w]: del o[w]
    return o
def mul(a, b):
    o = {}
    for u, x in a.items():
        for v, y in b.items(): o[u + v] = o.get(u + v, 0) + x * y
    return {w: c for w, c in o.items() if c}
@lru_cache(None)
def der(w, img):                      # derivation with c -> d and d -> img
    o = {}
    for i, x in enumerate(w):
        z = w[:i] + ('d' if x == 'c' else img) + w[i+1:]; o[z] = o.get(z, 0) + 1
    return o
def pyr(p):                           # cd-index of the pyramid
    o = {}
    for w, c in p.items(): o = add(add(o, {w + 'c': c}), der(w, 'cd'), c)
    return o
def cop(w):                           # coproduct as [(left, right, coefficient)]
    o = []
    for i, x in enumerate(w):
        for l, r, k in ([('', '', 2)] if x == 'c' else [('c', '', 1), ('', 'c', 1)]):
            o.append((w[:i] + l, r + w[i+1:], k))
    return o
def right(v, p):                      # A_v: left factors of the words that end in v
    return {w[:len(w)-len(v)]: c for w, c in p.items() if w.endswith(v)}
@lru_cache(None)
def nu(v):                            # words w with the coefficient of v in G*(w)
    return {w: der(w, 'dc')[v] for w in words(deg(v) - 1) if der(w, 'dc').get(v)}

# ---------- polynomials in t: tuples of coefficients without trailing zeros
def strip(r):
    r = list(r)
    while r and r[-1] == 0: r.pop()
    return tuple(r)
def tr(f, m): return strip(f[:m+1])   # drop degrees above m
def padd(a, b, k=1):
    n = max(len(a), len(b))
    return strip((a[i] if i < len(a) else 0) + k * (b[i] if i < len(b) else 0) for i in range(n))
def pmul(a, b):
    if not a or not b: return ()
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x * y
    return strip(r)
def rev(f, n):                        # t^n f(1/t)
    r = [0] * (n + 1)
    for i, x in enumerate(f): r[n-i] += x
    return strip(r)
def tm1(k):
    r = (1,)
    for _ in range(k): r = pmul(r, (-1, 1))
    return r
def nabla(l, p): return tr(pmul((1, -1), l), p // 2)

# ---------- the right module of Section 1
def act(f, p, w):
    for x in w:
        if x == 'c': f = tr(pmul((1, -1), f), (p + 1) // 2); p += 1
        else:
            top = f[p//2] if p % 2 == 0 and len(f) > p // 2 else 0
            f = (0,) * (p // 2 + 1) + (top,) if top else (); p += 2
    return f
def actp(f, p, q):
    o = ()
    for w, c in q.items(): o = padd(o, act(f, p, w), c)
    return o
def gam(q): return actp((1,), 0, q)
def N(v, p): return gam(right(v, p))
def T(f, p, a, lam): return tr(pmul(f, rev(a, lam)), (p + lam) // 2)      # trunc(f * a^)
def ell_of(f, p):                     # the symmetric polynomial with nabla(ell) = f
    o = ()
    for j, c in enumerate(f): o = padd(o, (0,) * j + (c,) * (p - 2*j + 1))
    return o
def Yclosed(f, p, a, r):              # right side of (2.1); a = gamma(w), r = |w|
    return tr(pmul(ell_of(f, p), padd(a, rev(a, r + 1), -1)), (p + r) // 2)

SIM = [{'': 1}]
for _ in range(13): SIM.append(pyr(SIM[-1]))

def part1(top):
    cnt = 0
    for n in range(12): need(gam(SIM[n]) == (1,), 'g of the simplex', n)
    for z in range(top + 1):
        for W in words(z):
            a = gam({W: 1}); ah = rev(a, z + 1); co = cop(W)
            h = tm1(z) if 'd' not in W else ()
            for l, r, k in co:
                if 'd' not in r: h = padd(h, pmul(gam({l: 1}), tm1(len(r))), k)
            need(pmul((1, -1), h) == padd(a, ah, -1), '(1.2)', W)
            need(gam({W + 'c': 1}) == padd(pmul((1, -1), a), gam({W + 'd': 1})), '(1.3)', W)
            for p in range(top + 1):
                for j in range(p // 2 + 1):
                    f = (0,) * j + (1,)
                    X = actp(f, p, pyr({W: 1})); Y = act(f, p, W)
                    for l, r, k in co:
                        lam = deg(l) + 1; t = T(f, p, gam({l: 1}), lam)
                        X = padd(X, actp(t, p + lam, pyr({r: 1})), k); Y = padd(Y, act(t, p + lam, r), k)
                    need(Y == Yclosed(f, p, a, z), '(2.1)', W, p, j)
                    need(X == padd(pmul(f, a), T(f, p, a, z + 1), -1), '(2.2)', W, p, j); cnt += 2
            for dv in range(2, z + 2):
                for v in words(dv):
                    if v[0] != 'd': continue
                    r = z + 1 - dv
                    s = pyr(right(v, {W: 1}))
                    for w, c in nu(v).items(): s = add(s, right(w, {W: 1}), c)
                    need(s == right(v, pyr({W: 1})), '(5.1)', W, v)
                    for p in range(1, top + 1):
                        for j in range(p // 2 + 1):
                            f = (0,) * j + (1,)
                            C = actp(f, p, right(v, pyr({W: 1})))
                            for l, rr, k in co:
                                lam = deg(l) + 1
                                if lam <= r: C = padd(C, actp(T(f, p, gam({l: 1}), lam), p + lam, right(v, pyr({rr: 1}))), k)
                            want = pmul(f, N(v, {W: 1}))
                            for w, c in nu(v).items(): want = padd(want, Yclosed(f, p, N(w, {W: 1}), r), c)
                            need(C == want, '(5.2)', W, v, p, j); cnt += 1
    print('part 1: word identities up to degree', top, 'ok,', cnt, 'cases', flush=True)

# ---------- face lattices
def lattice(F, n):
    full = (1 << n) - 1; faces = {full} | set(F); new = set(F)
    while new:
        nx = {x & f for x in new for f in F} - faces; faces |= nx; new = nx
    faces.add(0); order = sorted(faces, key=lambda x: bin(x).count('1')); rk = {}
    for i, x in enumerate(order): rk[x] = 0 if x == 0 else 1 + max(rk[y] for y in order[:i] if y & x == y)
    return order, rk
@lru_cache(None)
def amb(k):                           # (a-b)^k
    o = {'': 1}
    for _ in range(k): o = {**{w + 'a': c for w, c in o.items()}, **{w + 'b': -c for w, c in o.items()}}
    return o
def tocd(p, n):                       # ab-index to cd-index
    if n == 0: return {'': p['']} if p.get('') else {}
    A = {w[:-1]: c for w, c in p.items() if w[-1] == 'a'}; B = {w[:-1]: c for w, c in p.items() if w[-1] == 'b'}
    if n == 1: need(A == B, 'not Eulerian'); return {'c': A['']} if A else {}
    P2 = {w[:-1]: c for w, c in add(B, A, -1).items() if w[-1] == 'a'}
    P1 = add(B, {w + 'a': c for w, c in P2.items()}, -1)
    need(add(A, {w + 'b': c for w, c in P2.items()}, -1) == P1, 'not Eulerian')
    return add({w + 'c': c for w, c in tocd(P1, n - 1).items()}, {w + 'd': c for w, c in tocd(P2, n - 2).items()})
def cdall(order, rk, bot):            # cd-indices of all intervals [bot, z]
    up = [z for z in order if z & bot == bot and z != bot]; AB = {}; out = {}
    for z in up:
        r = rk[z] - rk[bot]; S = defaultdict(dict)
        for y in up:
            if y != z and y & z == y: S[rk[y]-rk[bot]] = add(S[rk[y]-rk[bot]], AB[y])
        o = dict(amb(r - 1))
        for k, s in S.items(): o = add(o, mul(s, mul({'b': 1}, amb(r - k - 1))))
        AB[z] = o; out[z] = tocd(o, r - 1)
    return out

def cat(k): return comb(2*k, k) // (k + 1)
def gtop(i):                          # g_i^{2i} as a cd-polynomial
    o = {}
    for w in words(2 * i):
        ks = [len(x) for x in w.split('d')]
        if all(k % 2 == 0 for k in ks):
            v = (-1) ** (sum(ks) // 2)
            for k in ks: v *= cat(k // 2)
            o[w] = v
    return o
def seqs(l, mx):
    if l == 0: yield (); return
    for a in range(mx + 1):
        for r in seqs(l - 1, mx - a): yield (a,) + r
@lru_cache(None)
def L13(n, q):                        # formula (13) of arXiv 2609.22078, right augmented
    if q == 0: return {'c' * n: 1}
    p = n - 2*q + 2; o = {}
    for l in range(q):
        H = gtop(q - l - 1)
        for a in seqs(l, p):
            u = ''.join('c' * x + 'd' for x in a); s = p - sum(a)
            if s >= 1: o = add(o, {u + 'c' * s + w: 2**l * c for w, c in H.items()})
            if s >= 2: o = add(o, {u + 'c' * (s - 2) + 'd' + w: 2**l * c for w, c in H.items()})
    for a in seqs(q, n - 2*q): o = add(o, {''.join('c' * x + 'd' for x in a) + 'c' * (n - 2*q - sum(a)): 2**q})
    return o
def gamma_of(f, n):                   # gamma-coefficients of a symmetric polynomial of degree n
    f = list(f) + [0] * (n + 1 - len(f)); need(f == f[::-1], 'not symmetric', f); g = []
    for i in range(n // 2 + 1):
        c = f[i]; g.append(c)
        for j in range(n - 2*i + 1): f[i+j] -= c * comb(n - 2*i, j)
    need(not any(f)); return g
def simplex_gamma(n):                 # from binomial Eulerian polynomials
    E = [[1]]
    for m in range(1, n + 2):
        e = [0] * m
        for k in range(m): e[k] = sum((-1)**j * comb(m + 1, j) * (k + 1 - j)**m for j in range(k + 1))
        E.append(e)
    f = [1] + [0] * (n + 1)
    for m in range(1, n + 2):
        for k, c in enumerate(E[m]): f[k+1] += comb(n + 1, m) * c
    return gamma_of(f, n + 1)

def check(F, n, verts, stats):
    order, rk = lattice(F, n); top = (1 << n) - 1; d = rk[top] - 1; ph = cdall(order, rk, 0)
    below = {z: [y for y in order if y != z and y & z == y] for z in order}
    gg = {0: (1,)}
    for z in order[1:]:               # toric g from its defining recursion
        h = ()
        for y in below[z]: h = padd(h, pmul(gg[y], tm1(rk[z] - 1 - rk[y])))
        gg[z] = nabla(h, rk[z] - 1); need(gg[z] == gam(ph[z]), '(1.1)')
    PHI = ph[top]
    vs = [v for l in range(2, d + 1) for v in words(l) if v[0] == 'd']
    for l in range(d + 1):
        for v in words(l): need(all(x >= 0 for x in padd(N(v, PHI), N(v, SIM[d]), -1)), 'Theorem A', v, F); stats['A'] += 1
    # left augmented Chow polynomial from the definition: sum over faces of x^rank g(1/x) H(P/F)
    H = {top: (1,)}
    for z in reversed(order[:-1]):    # H of [z, top]: sum over chains
        h = ()
        for y in order:
            if y != z and y & z == z: h = padd(h, pmul(tm1(rk[y] - rk[z] - 1), H[y]))
        H[z] = h
    LA = ()
    for z in order: LA = padd(LA, pmul(rev(gg[z], rk[z]), H[z]))
    ga = gamma_of(LA, d + 1); sg = simplex_gamma(d)
    need(ga == [sum(c * PHI.get(w[::-1], 0) for w, c in L13(d, q).items()) for q in range((d + 1) // 2 + 1)], 'formula (13)')
    need(all(x >= y for x, y in zip(ga, sg)), 'Corollary B'); stats['B'] += 1
    for i in verts:
        V = 1 << i; up = [x for x in order if x & V]; q = {x: cdall(order, rk, x) for x in up if x != top}
        ell = {V: (1,)}
        for x in up[1:]:              # local h-polynomials (3.1)
            p = rk[x] - 1; s = ()
            for y in below[x]:
                if not y & V: s = padd(s, pmul(gg[y], tm1(p - rk[y])))
            for y in below[x]:
                if y & V: s = padd(s, pmul(ell[y], rev(gam(q[y][x]), rk[x] - rk[y])), -1)
            ss = list(s) + [0] * (p + 1 - len(s))
            need(ss == ss[::-1] and min(ss) >= 0 and all(ss[j] >= ss[j-1] for j in range(1, p // 2 + 1)), 'local h', ss)
            ell[x] = s; stats['local h'] += 1
        nab = {x: nabla(ell[x], rk[x] - 1) for x in up}; Dx = {V: {'': 1}}
        for x in up[1:]:
            s = nab[x]; o = dict(ph[x]); st = nab[x]
            for y in below[x]:
                if y & V:
                    s = padd(s, pmul(nab[y], gam(q[y][x]))); o = add(o, mul(Dx[y], pyr(q[y][x])), -1)
                    st = padd(st, T(nab[y], rk[y] - 1, gam(q[y][x]), rk[x] - rk[y]))
            need(s == gg[x], '(3.2)'); Dx[x] = o; need(all(c >= 0 for c in o.values()), 'D_x'); need(gam(o) == st, '(4.2)')
        for v in vs:
            k = d - deg(v); tot = N(v, pyr(q[V][top]))
            for x in up[1:]:
                e = rk[x] - 1
                if e > k:
                    cut = [m for m in range(len(v) + 1) if deg(v[:m]) == e - k]
                    if not cut: continue
                    v1, v2 = v[:cut[0]], v[cut[0]:]
                    c = 1 if x == top else pyr(q[x][top]).get(v2, 0); t = tuple(c * y for y in N(v1, Dx[x])) if c else ()
                else:
                    Z = q[x][top]; t = pmul(nab[x], N(v, Z))
                    for w, c in nu(v).items(): t = padd(t, Yclosed(nab[x], e, N(w, Z), k - e), c)
                need(all(y >= 0 for y in t), 'nonnegative term', v); tot = padd(tot, t)
            need(tot == N(v, PHI), 'Section 6', v); stats['Section 6'] += 1
    return len(order)

def pyramid(F, n): return [f | 1 << n for f in F] + [(1 << n) - 1], n + 1
def bipyr(F, n): return [f | 1 << n for f in F] + [f | 1 << (n + 1) for f in F], n + 2
def prism(F, n): return [f | f << n for f in F] + [(1 << n) - 1, ((1 << n) - 1) << n], 2 * n
def dual(F, n): return [sum(1 << j for j, f in enumerate(F) if f >> i & 1) for i in range(n)], len(F)
def push(F, n, rnd):                  # new vertex beyond exactly one facet of a polytope (stacking)
    f = rnd.choice(F); order, rk = lattice(F, n); r = rk[f]
    ridges = [x for x in order if rk[x] == r - 1 and x & f == x]
    return [g for g in F if g != f] + [x | 1 << n for x in ridges], n + 1

# Two larger 6-polytopes in which higher terms of (4.2) matter.
EXTRA = {('ppbr', 3), ('bpbr', 3)}
def part23(low, top, limit, rounds):
    stats = defaultdict(int); cnt = big = 0
    need([simplex_gamma(n) for n in range(1, 5)] == [[1, 1], [1, 4], [1, 11, 5], [1, 26, 43]], 'simplex values')
    for d in range(low, top + 1):
        for ops in product('pbr', repeat=d - 2):
            for m in (3, 5):
                F, n = [(1 << i) | (1 << ((i + 1) % m)) for i in range(m)], m
                for o in ops: F, n = {'p': pyramid, 'b': bipyr, 'r': prism}[o](F, n)
                if n > limit and (''.join(ops), m) not in EXTRA: continue
                big = max(big, check(F, n, [0, n - 1], stats)); cnt += 1
    rnd = random.Random(20261227)
    for _ in range(rounds):           # random stackings, polars, pyramids, bipyramids, prisms
        m = rnd.randint(3, 6); F, n = [(1 << i) | (1 << ((i + 1) % m)) for i in range(m)], m; d = 2
        for _ in range(rnd.randint(3, 7)):
            o = rnd.choice('sssdpbr')
            if o == 's': F, n = push(F, n, rnd)
            elif o == 'd': F, n = dual(F, n)
            elif d < top: F, n = {'p': pyramid, 'b': bipyr, 'r': prism}[o](F, n); d += 1
        if d < 3 or n > limit + 4 or len(F) > 30: continue
        big = max(big, check(F, n, [rnd.randrange(n)], stats)); cnt += 1
    print('parts 2 and 3:', cnt, 'polytopes of dimension', '%d-%d' % (low, top) if low < top else low, 'ok, largest face lattice', big, dict(stats), flush=True)

if __name__ == '__main__':
    long = '--long' in sys.argv[1:]; t0 = time.time()
    part1(7 if long else 6)
    part23(3, 5, 13, 150)
    part23(6, 6, 13 if long else 9, 0)
    print('all checks passed in %.0f s' % (time.time() - t0))
