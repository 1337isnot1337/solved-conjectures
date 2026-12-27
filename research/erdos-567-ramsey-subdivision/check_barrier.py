"""Finite checks of the inequalities in spectral-barrier.md."""
import numpy as np
from fractions import Fraction as Q
from itertools import combinations

def multipartite(m, s):
    n = m*s; g = np.arange(n)//s
    return (g[:, None] != g[None, :]).astype(np.int64)

def subset_graph(v, k, sizes):
    S = [frozenset(c) for c in combinations(range(v), k)]
    n = len(S); A = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for j in range(i):
            if len(S[i] & S[j]) in sizes: A[i, j] = A[j, i] = 1
    return A

def grid_like(q):
    # collinearity graph of the points of AG(2,q) with t chosen directions, q prime
    out = []
    for t in (2, (q+1)//2, q):
        n = q*q; A = np.zeros((n, n), dtype=np.int64)
        for d in range(t):
            f = np.array([(y-d*x) % q for x in range(q) for y in range(q)])
            A |= (f[:, None] == f[None, :])
        np.fill_diagonal(A, 0); out.append((f'AG(2,{q}) t={t}', A))
    return out

def tuples(A):
    # ordered (a,b,c,d,e) distinct with ab, ac, bc, ad, bd, ce, de adjacent
    C = A @ A; total = 0; n = len(A)
    for a in range(n):
        for b in np.nonzero(A[a])[0]:
            P = np.nonzero(A[a] & A[b])[0]
            W = C[np.ix_(P, P)]
            total += int(W.sum()-np.trace(W)) - 2*len(P)*(len(P)-1)
    return total

def brute(A):
    n = len(A); r = range(n); k = 0
    for a in r:
        for b in r:
            if not A[a, b]: continue
            P = [c for c in r if A[a, c] and A[b, c]]
            for c in P:
                for d in P:
                    if c != d: k += sum(1 for e in r if e not in (a, b) and A[c, e] and A[d, e])
    return k

graphs = [(f'K_{m}x{s}', multipartite(m, s)) for m, s in ((12, 1), (40, 1), (20, 2), (45, 2), (100, 2))]
graphs += [('J(9,2)', subset_graph(9, 2, {1})), ('J(9,3)', subset_graph(9, 3, {2})),
           ('J(10,4) meet 2-3', subset_graph(10, 4, {2, 3})), ('Kneser(9,2)', subset_graph(9, 2, {0}))]
graphs += grid_like(7) + grid_like(11)
for A in (multipartite(4, 2), subset_graph(5, 2, {1})):
    assert tuples(A) == brute(A)
used = 0
for name, A in graphs:
    n = len(A); D = int(A[0].sum()); assert (A.sum(1) == D).all()
    P = max(1.0, -np.linalg.eigvalsh(A.astype(float))[0]); P = round(P) if abs(P-round(P)) < 1e-8 else P
    K = float(Q(int(np.trace(A @ A @ A)), n*D)); N = tuples(A)
    eps = 1e-7*D
    assert K >= D/P-P-eps and K >= D*(D+P)/n-P-eps, name
    assert N >= n*D*(K*K*(D*D/n-2)-K*D)-1e-6*n*D**4 or D*D <= 2*n, name
    big = D >= 3*P*n**.5
    if big:
        used += 1; assert 5*N*n*n >= 2*D**7, name
    print(f'{name:18} n={n:4} D={D:4} P={P:6.3f} D/(P sqrt n)={D/P/n**.5:6.3f} N n^2/D^7={N*n*n/D**7:7.3f}', 'hypothesis' if big else '')
print('all inequalities hold,', used, 'graphs met the main hypothesis')
