"""Exact checks for ternary/START.md: the scalar sums, (2) and (3) for the function Y."""
from math import comb
from itertools import product
MODS = {2: (2, 2), 3: (1, 2, 0), 4: (1, 0, 0, 2)}   # y^m = -(...) tested below
def field(m):
    q = 3**m
    digs = [tuple((n // 3**i) % 3 for i in range(m)) for n in range(q)]
    num = {d: n for n, d in enumerate(digs)}
    for low in product(range(3), repeat=m):
        red = tuple(-c % 3 for c in low)
        def times_x(v):
            c = v[-1]
            return tuple(((v[i-1] if i else 0) + c*red[i]) % 3 for i in range(m))
        v, seen = tuple([1] + [0]*(m-1)), []
        for _ in range(q-1):
            seen.append(v); v = times_x(v)
        if len(set(seen)) == q-1 and v == seen[0]:
            break
    exp = [num[v] for v in seen]; log = {e: i for i, e in enumerate(exp)}
    add = [[num[tuple((x+y) % 3 for x, y in zip(digs[a], digs[b]))] for b in range(q)] for a in range(q)]
    neg = [num[tuple(-x % 3 for x in digs[a])] for a in range(q)]
    mul = lambda a, b: 0 if not a or not b else exp[(log[a]+log[b]) % (q-1)]
    power = lambda a, k: (1 if k == 0 else 0) if not a else exp[log[a]*k % (q-1)]
    return q, add, neg, mul, power, exp
def total(add, xs):
    r = 0
    for x in xs: r = add[r][x]
    return r
tested = 0
for m in (2, 3, 4):
    q, add, neg, mul, power, exp = field(m)
    L = (q-1)//2
    inv = lambda a: power(a, q-2)
    for C in (exp[1], exp[3]):
        S = range(1, q)
        t = {s: mul(C, inv(s)) for s in S}
        diff = {s: add[s][neg[t[s]]] for s in S}
        tau = {s: mul(neg[t[s]], inv(diff[s])) for s in S}
        for j in range(1, q-1):
            assert total(add, (power(tau[s], j) for s in S)) == (-1 + (-1)**j*comb(L, j)) % 3
        def E(j): return [mul(diff[s], add[power(tau[s], j)][neg[tau[s]]]) for s in S]
        def B(x, y): return add[total(add, map(mul, x, y))][mul(total(add, x), total(add, y))]
        for k in range(1, m):
            P = 3**k
            v = add[B(E(P+1), E(P+1))][neg[B(E(P), E(P+2))]]
            assert v == add[C][C] and v; tested += 1
        for mask in range(1, 2**m):
            twos = [i for i in range(m) if mask >> i & 1]
            if len(twos) < 2: continue
            X = sum(2*3**i for i in twos)
            js = [j for j in range(1, X) if all((j//3**i) % 3 <= (X//3**i) % 3 for i in range(m))]
            assert total(add, (B(E(j), E(X-j)) for j in js)) != 0; tested += 1
print("start checks passed:", tested)
