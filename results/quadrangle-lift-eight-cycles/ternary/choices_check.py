"""Exact test of the totals chosen in ternary/TWO.md and ternary/ALL.md.

For every set S of retained twos and every D allowed by START.md, some choice of
totals named in the proof must give a nonzero moment.  The moment is evaluated from
its definition as sums over the field, using formula (7) of PATHS.md modulo 3.
"""
import sys
from itertools import combinations, product
import numpy as np

def run(m):
    q = 3**m; L = (q-1)//2
    dig = np.array([[(n // 3**i) % 3 for i in range(m)] for n in range(q)])
    small = np.array([[1, 0, 0], [1, 1, 0], [1, 2, 1]])
    binom = np.ones((q, q), dtype=np.int64)
    for i in range(m):
        binom = binom * small[dig[:, i][:, None], dig[:, i][None, :]] % 3
    sign = np.where(np.arange(q) % 2, -1, 1)
    # I[j, e] = sum over s != 0 of tau^j u^e, for e modulo q-1
    I = np.zeros((q, q-1), dtype=np.int64)
    for e in range(L):
        v = sign*(binom[L+e] - binom[e]) - (e == 0)
        I[:, e] = v % 3; I[:, e+L] = -v % 3
    def moment(js, ks, K, D, H):
        h = H//2
        r = np.array([r for r in range(1, H) if binom[D, r] and binom[D, H-r]])
        if not len(r): return 0
        b = binom[D, r]*binom[D, H-r]; l = H-r
        J, k = js[:, None], ks[:, None]
        g = lambda i, e: I[i, e % (q-1)]
        # t^r + tau^j (s^r - t^r) with s = u t, t^2 = C/u: normalized powers of u
        pr = (g(0, -h) + g(J, r-h) - g(J, -h) + g(k, l-h) - g(k, -h)
              + g(K, h) - g(K, r-h) - g(K, l-h) + g(K, -h))
        even = r % 2 == 0
        zj = np.where(even, g(0, -(r//2)) + g(J, r//2) - g(J, -(r//2)), 0)
        zk = np.where(even, g(0, -(l//2)) + g(k, l//2) - g(k, -(l//2)), 0)
        return int((b*(pr + zj*zk)).sum() % 3)
    def totals(D, S):
        d = dig[D]; zeros = [i for i in range(m) if d[i] == 0]
        low = max(zeros)+1 if zeros else 0
        suf = range(low, m)
        ones = [i for i in suf if d[i] == 1]
        base = sum(2*3**i for i in suf if d[i] == 2)
        if len(S) == 2:
            full = sum(2*3**i for i in range(m) if d[i] == 2)
            yield full
            b = max(S)
            for k in range(1, b+1):
                if d[k] == 0:
                    yield sum(2*3**i for i in range(m) if d[i] == 2 and not 1 <= i <= k)
            tw = [i for i in range(1, b) if d[i] == 2]
            if tw and all(d[k] == 1 for k in range(tw[-1]+1, b+1)):
                i = tw[-1]
                yield full - 2*3**i + (3**(b-i)+1)*3**i
            return
        yield base
        for n in (1, 2):
            for c in combinations(ones, n):
                yield base + sum(2*3**i for i in c)
        for j in ones:
            if j > low and d[j-1] == 2:
                for v in (4, 6):
                    yield base - 2*3**(j-1) + v*3**(j-1)
    pairs = 0
    allowed = [D for D in range(L+1, q-1) if (dig[D] == 2).sum() >= 2]
    for size in range(2, m):
        for rest in combinations(range(1, m), size-1):
            S = (0,)+rest
            if size > 2 and m-1 in S: continue
            X = sum(2*3**i for i in S)
            js = np.array([sum(c*3**i for c, i in zip(cs, S)) for cs in product(range(3), repeat=size)])
            for D in allowed:
                pairs += 1
                ok = False
                for H in dict.fromkeys(totals(D, S)):
                    if not 0 < H <= q-1 or not 0 <= 2*D-H <= q-1: continue
                    inner = js[(js > 0) & (js < X)]
                    if moment(inner, X-inner, X, D, H): ok = True; break
                    if size > 2:
                        for i in range(1, max(S)):
                            if i in S: continue
                            if moment(js+3**i, X-js+3**i, X+2*3**i, D, H): ok = True; break
                        if ok: break
                assert ok, ("no choice works", m, S, D, list(dig[D]))
    print(f"q=3^{m}: {pairs} pairs (S, D), each excluded by a stated choice")

for m in map(int, sys.argv[1:] or (3, 4, 5)):
    run(m)
