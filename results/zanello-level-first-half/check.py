"""Light cross-check of Theorem 2: level algebras in three variables from
random structured functionals over GF(p). Usage: check.py p seed seconds"""
import random, sys, time
from math import comb
p, seed, limit = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rnd = random.Random(seed)
def mons(d): return [(a, b, d-a-b) for a in range(d+1) for b in range(d+1-a)]
M = {d: mons(d) for d in range(16)}
def rank(rows):
    piv = {}
    for r in rows:
        r = [x % p for x in r]
        for c, q in piv.items():
            if r[c]:
                f = r[c]; r = [(x-f*y) % p for x, y in zip(r, q)]
        c = next((j for j, x in enumerate(r) if x), None)
        if c is not None:
            inv = pow(r[c], -1, p); piv[c] = [x*inv % p for x in r]
    return len(piv)
def functional(e):
    kind = rnd.randrange(4); F = {}
    if kind == 0:
        for m in rnd.sample(M[e], rnd.randint(1, min(6, len(M[e])))): F[m] = rnd.randrange(1, p)
    elif kind == 1:
        for _ in range(rnd.randint(1, 12)):
            P = [rnd.randrange(p) for _ in range(3)]; c = rnd.randrange(1, p)
            for m in M[e]:
                F[m] = (F.get(m, 0)+c*pow(P[0], m[0], p)*pow(P[1], m[1], p)*pow(P[2], m[2], p)) % p
    elif kind == 2:
        for m in M[e]: F[m] = rnd.randrange(p)
    else:
        s = rnd.randint(1, e)
        for m in M[e]:
            if m[0] < s and m[1] < max(1, e-s): F[m] = rnd.randrange(p)
    return F
def hilbert(Fs, e):
    h = []
    for i in range(e+1):
        cols = M[e-i]
        h.append(rank([[F.get((u[0]+v[0], u[1]+v[1], u[2]+v[2]), 0) for F in Fs for v in cols] for u in M[i]]))
    return h
def oseq(d):
    if d[0] != 1 or min(d) < 0: return False
    for i in range(1, len(d)-1):
        a, g, j = d[i], 0, i
        while a > 0:
            u = j
            while comb(u+1, j) <= a: u += 1
            a -= comb(u, j); g += comb(u+1, j+1); j -= 1
        if d[i+1] > g: return False
    return True
t0 = time.time(); n = strict = 0; seen = set()
while time.time()-t0 < limit:
    e = rnd.randint(2, 9); Fs = [functional(e) for _ in range(rnd.randint(1, 5))]
    h = hilbert(Fs, e)
    if h[0] != 1: continue
    n += 1; seen.add(tuple(h)); m = (e+1)//2
    assert all(h[i] <= h[j] for i in range(e+1) for j in range(i, e-i+1)), (h, Fs)
    assert oseq([1]+[h[i]-h[i-1] for i in range(1, m+1)]), (h, Fs)
    strict += any(h[j] > h[j+1] for j in range(e) if j+1 <= e//2+1)
print(f'p={p} algebras={n} distinct={len(seen)} all pass')
