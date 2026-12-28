"""Finite checks for shattered r-systems in maximal intersecting families.

Enumerates every maximal intersecting family on [n] for n = 2 through 6, and for each one
finds the largest shattered system of disjoint r-sets straight from the
definition. Compares with the criterion used in Section 2 of PROOF.md and with
the lower bound of Theorem 1. It does not test the asymptotic upper bounds.
Then it tests both formulas of SEPARABLE.md on all families for n = 2 through 4.
A failed check raises CheckFailed, also under python3 -O.
"""
from itertools import combinations, product

class CheckFailed(Exception):
    pass

def require(condition, *details):
    if not condition:
        raise CheckFailed(*details)

def families(n):
    """All maximal intersecting families: choose one set from every complementary
    pair so that the chosen sets pairwise meet."""
    full = (1 << n) - 1
    reps = sorted((a for a in range(1 << n) if a < (full ^ a)),
                  key=lambda a: -abs(bin(a).count("1") - n / 2))
    out = []
    def go(i, chosen):
        if i == len(reps):
            out.append(frozenset(chosen)); return
        for c in (reps[i], full ^ reps[i]):
            if c and all(c & d for d in chosen):
                chosen.append(c); go(i + 1, chosen); chosen.pop()
    go(0, [])
    return out

def systems(n, r, k, start=0, used=0):
    if k == 0:
        yield (); return
    for x in range(start, n):
        if used >> x & 1: continue
        rest = [y for y in range(x + 1, n) if not used >> y & 1]
        for c in combinations(rest, r - 1):
            A = (x,) + c
            m = sum(1 << y for y in A)
            for tail in systems(n, r, k - 1, x + 1, used | m):
                yield (A,) + tail

def shattered(F, M):
    V = sum(1 << y for A in M for y in A)
    traces = {f & V for f in F}
    return all(sum(1 << y for y in S) in traces for S in product(*M))

def criterion(F, M):
    V = sum(1 << y for A in M for y in A)
    return all((V ^ sum(1 << y for y in S)) not in F for S in product(*M))

counts = {2: 2, 3: 4, 4: 12, 5: 81, 6: 2646}
for n in range(2, 7):
    fam = families(n)
    require(len(fam) == counts[n], "number of families", n, len(fam), counts[n])
    for r in (2, 3):
        if r > n: continue
        S = {k: list(systems(n, r, k)) for k in range(1, n // r + 1)}
        worst = n
        for F in fam:
            best = 0
            for k in S:
                got = False
                for M in S[k]:
                    a = shattered(F, M)
                    require(a == criterion(F, M), "criterion", n, r, sorted(F), M)
                    got |= a
                if got: best = k
            worst = min(worst, best)
        require(worst >= n // (2 * r - 1), "lower bound", n, r, worst)
        print(f"n={n} r={r} families={len(fam)} guaranteed={worst} floor(n/(2r-1))={n//(2*r-1)}", flush=True)

# SEPARABLE.md: every family of subsets of a set with n = 2, 3 or 4 elements
from math import comb, prod
for n in range(2, 5):
    N = 1 << n
    sep = {(x, y): sum(1 << a for a in range(N) if a >> x & 1 and not a >> y & 1)
           for x in range(n) for y in range(n) if x != y}
    for t in range(2, n + 1):
        T_sets = list(combinations(range(n), t))
        need_s = [[sep[p] for p in sep if p[0] in T and p[1] in T] for T in T_sets]
        need_r = [[sum(1 << a for a in range(N) if [y for y in T if a >> y & 1] == [x])
                   for x in T] for T in T_sets]
        smax = rmax = 0
        for f in range(1 << N):
            size = bin(f).count("1")
            if size > smax and not any(all(f & m for m in ms) for ms in need_s): smax = size
            if size > rmax and not any(all(f & m for m in ms) for ms in need_r): rmax = size
        s = 1 + prod((n + i) // (t - 1) + 1 for i in range(t - 1))
        r = 1 + sum(comb(n, i) for i in range(t))
        require((smax + 1, rmax + 1) == (s, r), "separation formulas", n, t, smax + 1, s, rmax + 1, r)
        print(f"n={n} t={t} s(n,t)={s} r(n,t)={r} confirmed on all {1 << N} families")
print("all finite checks passed")
