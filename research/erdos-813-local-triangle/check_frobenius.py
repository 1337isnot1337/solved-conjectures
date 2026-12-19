#!/usr/bin/env python3
"""Local identities from FROBENIUS.md in F2 < F4 < F64. Run with assertions on."""

from collections import defaultdict
from itertools import combinations, product


def multiply(a, b):
    # The polynomial is X^6 + X + 1 over F2.
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        if a & 64:
            a ^= 67
        b >>= 1
    return z


F = range(64)
mul = [[multiply(a, b) for b in F] for a in F]
assert all(set(mul[a]) == set(F) for a in F if a)
sq = [mul[a][a] for a in F]
sigma = [sq[sq[a]] for a in F]
power = [mul[a][sigma[a]] for a in F]
tr = [a ^ sigma[a] ^ sigma[sigma[a]] for a in F]
K = tuple(a for a in F if sigma[a] == a)
assert len(K) == 4 and set(tr) == set(K)
assert len(set(power)) == 64
inv = {a: mul[a].index(1) for a in F if a}
coeff = {a ^ mul[2][b] ^ mul[4][c]: (a, b, c) for a, b, c in product(K, repeat=3)}
assert len(coeff) == 64
pi = {x: tuple(a ^ sq[a] for a in coeff[x]) for x in F}
P = {(a, b): a ^ (a & b) ^ b for a, b in product(range(2), repeat=2)}
C = {(a, b, P[a, b]) for a, b in P}
T = {x for x in F if pi[x] in C}
assert len(T) == 32


def tangent_checks():
    for point in product(range(2), repeat=3):
        active = 0
        for a, b in P:
            x, y, z = point
            if z ^ (b & x) ^ (a & y) == P[a, b]:
                active += 1
                if point in C:
                    assert point == (a, b, P[a, b])
        assert active == (1 if point in C else 3)
    count = 0
    # For each pair compute the witnesses on its affine F4-line.
    for t, s in combinations(F, 2):
        h = t ^ s
        if not any((t ^ mul[z][h]) in T and (s ^ mul[z][h]) in T for z in K):
            continue
        for a, b in P:
            def lift(x):
                u, v, w = coeff[x]
                return w ^ mul[b][u] ^ mul[a][v]

            if lift(t) == lift(s) and lift(t) ^ sq[lift(t)] == P[a, b]:
                assert pi[t] == pi[s]
                count += 1
    return count


def trace_checks():
    count = 0
    for b in K[1:]:
        table = defaultdict(set)
        for t, s in product(F, repeat=2):
            if t != s:
                h = mul[b][t ^ s]
                k = mul[b][power[t] ^ power[s]]
                table[h, k].add(t)
        for h in F[1:]:
            for k in F:
                ts = table[h, k]
                quotient = mul[k][inv[power[h]]]
                assert bool(ts) == (tr[quotient] == inv[b])
                if ts:
                    t = min(ts)
                    step = mul[h][inv[b]]
                    assert ts == {t ^ mul[z][step] for z in K}
                count += 1
    return count


def triangle_checks():
    count = 0
    for a, b in combinations(K[1:], 2):
        for t, s in product(F, repeat=2):
            u = mul[inv[a ^ b]][mul[a][t] ^ mul[b][s]]
            error = mul[a][power[t]] ^ mul[b][power[s]] ^ mul[a ^ b][power[u]]
            assert mul[a ^ b][error] == mul[mul[a][b]][power[t ^ s]]
            assert (error == 0) == (s == t == u)
            count += 1
    return count


def rigidity_checks():
    count = 0
    for A in K[1:]:
        for B in F:
            value = [mul[A][power[x]] ^ mul[sigma[B]][x] ^ mul[B][sigma[x]] for x in F]
            for x, y in combinations(F, 2):
                assert tr[mul[value[x] ^ value[y]][inv[power[x ^ y]]]] == A
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print("Trace tests", trace_checks())
    print("Triangle tests", triangle_checks())
    print("Cyclic coefficient tests", rigidity_checks())
    print("Tangent-plane pair tests", tangent_checks())
