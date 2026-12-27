"""Finite checks for shattered r-systems in maximal intersecting families.

Enumerates every maximal intersecting family on [n] (n <= 6), and for each one
finds the largest shattered system of disjoint r-sets straight from the
definition. Compares with the criterion of Lemma 1 and the bound of Theorem 1.
"""
import sys
from itertools import combinations, product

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

counts = {1: 1, 2: 2, 3: 4, 4: 12, 5: 81, 6: 2646}
for n in range(2, 7):
    fam = families(n)
    assert len(fam) == counts[n], (n, len(fam))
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
                    assert a == criterion(F, M)
                    got |= a
                if got: best = k
            worst = min(worst, best)
        assert worst >= n // (2 * r - 1)
        print(f"n={n} r={r} families={len(fam)} guaranteed={worst} floor(n/(2r-1))={n//(2*r-1)}", flush=True)
print("all finite checks passed")
