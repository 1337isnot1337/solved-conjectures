"""Integer replay for the maximum-maximum exclusion. See equal.md."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from pathlib import Path
import json

import numpy as np

N = 10**9
MIN_H = 24081000  # 1 - 2 y/3, rounded down
MAX_H = 24083000  # rounded up
THIRD = N // 3
HALF = N // 2


def ceil(a, b):
    return -((-a) // b)


def contract(box):
    """Tighten by (1), (3), (6), (8)-(10), or return None for an empty box."""
    (l, v, d, h), (u, w, y, i) = box
    for _ in range(6):
        # parameters lambda, v=T/lambda, delta, h=lambda e
        d = max(d, MIN_H + 2 * MIN_H * N // u, v * h // N)
        hi = HALF - d - 3 * (MIN_H * (N+l) + h*N) // (2*N)
        if hi <= 0:
            return
        y = min(y, ceil(3*hi*hi, 4*N))
        if d > y:
            return
        # L >= sqrt(4d/3)
        root = isqrt(4*d*N//3)
        i = min(i, ceil(y*N, v), ceil(2*(HALF-d-root)*N - 3*MIN_H*(N+l), 3*N))
        l = max(l, 2 * MIN_H * N // (y-MIN_H))
        u = min(u, ceil((2*(HALF-d-root)-3*h)*N, 3*MIN_H) - N)
        w = min(w, ceil(y*N, h))
        if l > u or v > w or h > i:
            return
        # lo, hi enclose L. Use a,b for k and p,q for T.
        lo = max(HALF-y-ceil(3*(MAX_H*(N+u)+i*N),2*N),root)
        e0, e1 = h*N//u, ceil(i*N,l)
        r0, r1 = HALF+e0//2, HALF+ceil(e1,2)
        a = max(l*N//w, lo*N//r1)
        b = min(ceil(u*N,v), ceil((N-lo)*N,N-r1))
        if y <= e0:
            return
        p = max(l*v//N, ((y+h)*N+MIN_H*(l+N))//(y-e0))
        q = min(ceil(u*w,N),ceil(y*N,e0))
        if lo > hi or a > b or p > q:
            return
        rad = hi*hi - 4*d*N//3
        if rad < 0:
            return
        # c and C enclose the minimum-vertex mass under nu.
        c = (hi-isqrt(rad)-1)//2
        beta = THIRD+c
        m, M = HALF+d//2, HALF+ceil(y,2)
        C = min(hi-d,ceil((hi*N+b*(N-r0))*w*w, N*(2*w*w+N*N)),
                ceil(((N-lo)*N-a*(N-r1))*v*v,N*(v*v-N*N)))
        if C < c:
            return
        # Cost of the maximum class and active mass upper bound
        phi = ceil(q*(N-r0)-h*v,N)+M-N+y
        if phi < 0:
            return
        B = min(THIRD+1+C, ceil(b*(N-r0-e0+ceil(min(2*C,hi)*N,2*p)),N),
                ceil(phi*N*N,v*v-N*N))
        if B < beta:
            return
        # B bounds beta from above. Use monotonicity in (6).
        assert 2*B-(THIRD+1)-d-hi > 0
        C = min(C, ceil(B,2), ceil(B*(B-THIRD-d),2*B-(THIRD+1)-d-hi))
        if c > C:
            return
        a = max(a, beta*N//(N-r0-e0+ceil(C*N,p)))
        if a > b:
            return
        # w0 and w1 bound the probability of auxiliary price zero.
        w0, w1 = max(0,r0-ceil(hi*N,a)),r1-lo*N//b
        if w1 < 0:
            return
        v = max(v,p*N//u,l*N//b)
        w = min(w,ceil(q*N,l),ceil(u*N,a))
        l = max(l,p*N//w,a*v//N)
        u = min(u,ceil(q*N,v),ceil(b*w,N))
        if l > u or v > w or 3*q*(M-r0) < (M-hi)*N:
            return
        # h v <= delta, T (M-r) >= M-b
        # The last h bound increases with T, so replace T by q first.
        i = min(i,ceil(y*N,v),ceil(y*(q-N)*u-MIN_H*(N+l)*u, u*N+q*N))
        if h > i:
            return
    return ((l,v,d,h),(u,w,y,i)), (r0,r1,m,M,lo,hi,a,b,p,q,c,C,beta,THIRD+1+C,w0,w1,e0,phi)


# Label units are 1/12. Each unfixed coordinate of a vertex belongs to
# a single equality class containing 1, 2 or 3 position coordinates.
Q = 12


def vertices(intervals, mask):
    """Closed vertices when the indicated open intervals are feasible."""
    linked = [i for i in range(3) if mask.count(1) - mask[i] == 2]
    possible = []
    (a, b), (c, d), (e, f), (g, h) = intervals
    for i, j in product(range(a, b+1), range(c, d+1)):
        k = Q - i - j
        if not e <= k <= f:
            continue
        for z in range(max([g] + [(i, j, k)[m] for m in linked]), h+1):
            point = (i, j, k, z)
            # Tight equations apart from the sum are pins and links to z.
            group = [m for m in linked if point[m] == z] + [3]
            free = {m for m, (l, u) in enumerate(intervals) if l < point[m] < u}
            n = len(free.difference(group))
            if all(m in free for m in group):
                if len(group) == 1:
                    continue
                n += 1
            if n <= 1:
                possible.append(point)
    if not possible:
        return []
    for s, (l, u) in enumerate(intervals):
        if l != u and (all(p[s] == l for p in possible) or all(p[s] == u for p in possible)):
            return []
    return possible


@cache
def patterns(coarse, cheap):
    intervals = ([(12, 12), (0, 12), (0, 0)] if coarse else
                 [(12, 12), (6, 12), (6, 6), (0, 6), (0, 0)])
    A = len(intervals)-1
    bins = range(A+1)
    records = []
    for t in combinations_with_replacement(bins, 3):
        for s in product(range(2), repeat=3):
            if any(t[j] == t[j+1] and s[j] > s[j+1] for j in (0, 1)):
                continue
            for v in bins:
                regions = [intervals[j] for j in (*t, v)]
                for p in vertices(regions, s):
                    for c in range(3):
                        if v == 0 and c != 2:
                            continue
                        if c == 2 and v == A and (cheap or any(
                                j == A and seen for j, seen in zip(t, s))):
                            continue
                        if t[0] == 0 and ((c == 0 and not s[0]) or (c == 2 and s[0])):
                            continue
                        for endpoint in range(1 if c == 0 else 2):
                            records.append((t, v, s, p, c, 2*c-1+endpoint if c else 0))

    t, v, s, p, c, endpoint = (np.array(vals, dtype=np.int64) for vals in zip(*records))
    triples = sorted(set(map(tuple, t)))
    parts = [(j, m) for j, trip in enumerate(triples) for m in sorted(set(trip))]
    E = np.array([np.all(t == trip, axis=1) for trip in triples], dtype=np.int64)
    V = np.array([v == j for j in bins], dtype=np.int64)
    U = np.array([(t == j).sum(axis=1) for j in bins]) * (Q//3)
    w = np.array([((t == j) * s).sum(axis=1) for j in bins]) * (Q//3)
    count = np.array([E[j] * (t == m).sum(axis=1) for j, m in parts])
    seen = np.array([E[j] * ((t == m) * s).sum(axis=1) for j, m in parts])
    labels = np.array([E[j] * ((t == m) * p[:, :3]).sum(axis=1) for j, m in parts])

    def skew(mat):
        return np.array([V[i]*mat[j]-V[j]*mat[i] for i, j in combinations(bins, 2)])

    return c, endpoint, E, V, U, w, s.sum(axis=1), p[:, 3], count, seen, labels, skew(w), skew(U)


def inequalities(params, coarse):
    (r0, r1, m0, m1, l0, l1, k0, k1, t0, t1, c0, c1,
     a0, a1, p0, p1, e0, cap) = params
    cheap = 3*(2*c0+m0) > 2*N
    c, index, E, V, U, w, F, x, n, seen, labels, edge, pair = patterns(coarse, cheap)
    prices = (0, k0, k1, t0, t1)
    assert max(map(abs, params)) <= 32*N
    G = np.take(prices, index)
    sure = (c == 0).astype(np.int64)
    hi, lo = m1*(Q-x)+l1*x, m0*(Q-x)+l0*x
    rows = []
    put = rows.append

    def both(row):
        put(row)
        put(-row)

    # Each row is scaled by Q*N. Round nonintegral coefficients DOWN.
    for j in range(3):
        put(V*(c == j)*(Q*N*F-3*hi))
        put(V*(c == j)*(3*lo-Q*N*F))
    put(Q*(N*seen-r1*n))
    put(Q*(r0*n-N*seen))
    put(Q*seen*G-m1*(Q*n-labels)-l1*labels)
    put(m0*(Q*n-labels)+l0*labels-Q*seen*G)
    both(Q*E*(G-N))
    put(Q*E*(N*sure-p1))
    put(Q*E*(p0-N*sure))
    both(N*U-Q*G*V)
    both(G*edge)
    both(G*pair)
    put(V*(Q*a0-N*U[-1]))
    put(V*(N*U[-1]-Q*a1))
    put(V*(Q*c0-N*U[0]))
    put(V*(N*U[0]-Q*c1))
    put(Q*E*(a0-G*V[-1]*(c < 2)))
    put(Q*(N*(V[-1]-V[0])-(N-r0-e0)))
    put(Q*(V[-1]*(t0-G)-cap))
    put(V[-1]*(N*(w[-1]-U[-1])+Q*m0-(Q//3)*N))

    def weighted(a):
        return np.take([Q*g*a//N for g in prices], index)

    put(V*(weighted(a0)-G*U[-1]))
    put(V*(weighted(c0)-G*U[0]))
    put(V*(G*U[0]+weighted(-c1)))
    both(E*(x-Q//3)*G)
    put(E*(Q*r0-hi))
    put(E*(lo-Q*r1))
    put(Q*E*(c0*N//t1-N*V[0]))
    put(Q*E*(N*V[0]-ceil(c1*N, t0)))
    put(Q*E*(c0-G*V[0]))
    put(Q*E*(G*V[0]-c1))
    put(Q*G*V[-1]*(c == 2)-N*U[-1]+Q*a0)
    put(Q*E*(a0-G*V[-1]))
    put(Q*E*(G*V[-1]-a1))
    put(Q*E*(N*V[-1]-(N-r0+ceil(c1*N, t0)-e0)))
    put(Q*E*(a0*N//k1-N*V[-1]))
    return np.vstack(rows)


def verify(file):
    nodes = iter(Path(file).read_text().splitlines())
    leaves = [0, 0, 0]

    def visit(box, depth=0):
        assert depth <= 50
        info = contract(box)
        if info is None:
            leaves[2] += 1
            return
        (low, high), params = info
        node = json.loads(next(nodes))
        if type(node) is int:
            j = node
            assert 0 <= j < 4
            m = (low[j] + high[j])//2
            assert low[j] < m < high[j]
            visit((low, high[:j]+(m,)+high[j+1:]), depth+1)
            visit((low[:j]+(m,)+low[j+1:], high), depth+1)
            return
        flag = node[0]
        assert all(type(x) is int and x >= 0 for x in node)
        assert flag in (0, 1) and len(node) % 2 == 1 and len(node) >= 3
        indices, weights = node[1::2], node[2::2]
        matrix = inequalities(params, flag)[indices]
        # Keep all products and partial sums strictly in the int64 range.
        assert sum(weights) * max(1, int(np.abs(matrix).max())) < 2**63
        score = np.array(weights, dtype=np.int64) @ matrix
        assert score.min() > 0, (low, high, score.min())
        leaves[flag] += 1

    visit(((N, 14*N//10, MIN_H, MIN_H), (7*N, 42*N//10, N//10, 72000000)))
    assert next(nodes, None) is None
    print("Verified boxes (fine, coarse, scalar):", *leaves)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    verify(Path(__file__).with_name("equal.tree"))
