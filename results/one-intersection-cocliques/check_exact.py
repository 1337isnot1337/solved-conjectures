#!/usr/bin/env python3
"""Exact checks for PROOF.md. The proof does not depend on them. Standard library only."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
import random

def lam(k, j):
    n = k*k - k + 1
    a = j*comb(n-k-j, k-j)
    b = (k-j)*comb(n-k-j, k-j-1) if j < k else 0
    return (-1)**(j-1)*(a-b) if j else b

def eigenvalues():
    for k in range(4, 81):
        n, q = k*k-k+1, k-1
        v = [lam(k, j) for j in range(k+1)]
        assert v[1] == v[2] == -(q+1)*comb(q*q-2, q-2) == -comb(q*q-1, q-1)
        assert all(x > v[1] for j, x in enumerate(v) if j not in (1, 2))
        assert v[0] == k*comb(n-k, k-1) == -(n-1)*v[1]
        assert comb(n, k) == n*comb(n-2, k-2) and n > 3*(k-1)

def direct(k=4):
    """Apply the graph itself to the product functions."""
    n = k*k-k+1
    sets = [frozenset(s) for s in combinations(range(n), k)]
    rng = random.Random(1)
    for j in range(k+1):
        def phi(s):
            p = 1
            for i in range(j):
                p *= (2*i in s) - (2*i+1 in s)
            return p
        for s in rng.sample(sets, 25) + [next(s for s in sets if phi(s))]:
            assert sum(phi(t) for t in sets if len(s & t) == 1) == lam(k, j)*phi(s)

def quadratic():
    """h from arbitrary pair weights agrees with the displayed formula, and the forced value h(2) is negative."""
    rng = random.Random(2)
    for k in (4, 5):
        A, B = range(k), range(k, 2*k)
        w = {p: F(rng.randint(-9, 9), rng.randint(1, 7)) for p in combinations(range(2*k), 2)}
        wa = sum(w[p] for p in combinations(A, 2)); wb = sum(w[p] for p in combinations(B, 2))
        wab = sum(w.values()) - wa - wb
        for i in range(k+1):
            v = [sum(w[p] for p in combinations(sorted(x+y), 2))
                 for x in combinations(A, i) for y in combinations(B, k-i)]
            assert sum(v)/len(v) == F(i*(i-1), k*(k-1))*wa + F((k-i)*(k-i-1), k*(k-1))*wb + F(i*(k-i), k*k)*wab
    for k in range(4, 200):
        h = lambda i: F((i-1)*(i-k+1), k-1)
        assert h(0) == h(k) == 1 and h(1) == h(k-1) == 0 and h(2) == F(3-k, k-1) < 0

def exceptional():
    """k = 3, n = 7: all cocliques of size 5, and none of size 6."""
    S = [frozenset(s) for s in combinations(range(7), 3)]
    ok = [sum(1 << j for j in range(35) if j != i and len(S[i] & S[j]) != 1) for i in range(35)]
    found = {5: [], 6: []}
    def rec(cur, cand):
        if len(cur) in found:
            found[len(cur)].append(tuple(cur))
        while cand:
            b = cand & -cand; i = b.bit_length()-1; cand ^= b
            rec(cur+[i], cand & ok[i])
    rec([], (1 << 35)-1)
    stars = sum(len(frozenset.intersection(*(S[i] for i in f))) == 2 for f in found[5])
    other = 0
    for f in found[5]:
        for T in combinations(range(7), 4):
            T = frozenset(T)
            if {S[i] for i in f} == {frozenset(s) for s in combinations(T, 3)} | {frozenset(range(7))-T}:
                other += 1
    assert (stars, other, len(found[5]), len(found[6])) == (21, 35, 56, 0)

if __name__ == "__main__":
    eigenvalues(); direct(); quadratic(); exceptional()
    print("all checks passed")
