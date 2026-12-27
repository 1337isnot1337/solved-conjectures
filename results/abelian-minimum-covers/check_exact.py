#!/usr/bin/env python3
"""Exact checks for PROOF.md. Standard library only.

1. For q = 3, 4, 5: build G_q, check closure, associativity on a generating set, and the
   orders, and list all isomorphism types of abelian subgroups by exhaustion.
2. For m = 4 and 6 <= m <= 30: run through all partitions of m and check the embedding
   of Theorem 2 coordinate by coordinate.
"""
from collections import Counter


def group(q):
    n = 2 ** q; h = n // 2
    A = sorted({1, n - 1, 1 + h, n - 1 - h}); assert len(A) == 4
    els = [(b, a, c) for b in range(n) for a in A for c in range(4) if (b - c) % 2 == 0]
    def mul(g, k): return ((g[0] + g[1] * k[0]) % n, g[1] * k[1] % n, (g[2] + k[2]) % 4)
    return els, mul


def types(els, mul):
    """Exponent vectors of all abelian subgroups, found by adding one generator at a time."""
    e = (0, 1, 0)
    def order(g):
        o, x = 1, g
        while x != e: x = mul(x, g); o += 1
        return o
    ords = {g: order(g) for g in els}
    com = {g: frozenset(k for k in els if mul(g, k) == mul(k, g)) for g in els}
    seen = {frozenset([e])}; todo = list(seen)
    while todo:
        H = todo.pop(); C = frozenset.intersection(*(com[k] for k in H)); done = set(H)
        for g in C:
            if g in done: continue
            K = set(H); x = g
            while x not in H: K |= {mul(k, x) for k in H}; x = mul(x, g)
            K = frozenset(K); done |= K if len(K) == 2 * len(H) else {g}
            if K not in seen: seen.add(K); todo.append(K)
    out = set()
    for H in seen:
        cnt = Counter(ords[k] for k in H); ranks = []; prev = 1; j = 1
        while prev < len(H):
            size = sum(v for o, v in cnt.items() if o <= 2 ** j)
            ranks.append((size // prev).bit_length() - 1); prev = size; j += 1
        out.add(tuple(sum(r > i for r in ranks) for i in range(ranks[0] if ranks else 0)))
    return out


def partitions(n, top=None):
    if n == 0: yield (); return
    for a in range(min(n, n if top is None else top), 0, -1):
        for rest in partitions(n - a, a): yield (a,) + rest


for q in (3, 4, 5):
    els, mul = group(q); S = set(els)
    assert len(els) == 2 ** (q + 3) and all(mul(g, k) in S for g in els for k in els)
    gens = [(1, 1, 1), (0, 2 ** q - 1, 0), (0, 1 + 2 ** (q - 1), 0)]
    assert all(mul(mul(g, k), l) == mul(g, mul(k, l)) for g in gens for k in els for l in els)
    T = types(els, mul)
    assert {(q, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)} <= T
    if q == 4: assert all(p in T for p in partitions(4)); print("order 128 contains all abelian groups of order 16")
    print("q =", q, "order", len(els), "abelian subgroup types", sorted(t for t in T if t))


def f(m): return sum(m // i for i in range(1, m + 1))


CAPS = lambda q: ((q, 1, 0, 0), (2, 2, 0, 0), (2, 1, 1, 0), (1, 1, 1, 1))
for m in range(6, 31):
    K = m // 6; quads = [(K + n, m // 2 + 1 - n, m - 2 * K + n, m - K + n) for n in range(1, K + 1)]
    used = [i for Q in quads for i in Q]; assert len(set(used)) == 4 * K and 1 <= min(used) and max(used) <= m
    order = sum(m // Q[0] + 3 for Q in quads) + sum(m // i for i in range(1, m + 1) if i not in used)
    assert order == f(m) - K
    for lam in partitions(m):
        L = lam + (0,) * (m - len(lam)); assert all(L[i] <= m // (i + 1) for i in range(m))
        for Q in quads:
            v = [L[i - 1] for i in Q]
            assert m // Q[0] >= 3 and any(all(a <= b for a, b in zip(v, c)) for c in CAPS(m // Q[0]))
print("Theorem 2 embedding checked for all partitions of m, 6 <= m <= 30")
