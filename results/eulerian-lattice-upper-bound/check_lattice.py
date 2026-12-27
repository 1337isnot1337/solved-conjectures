#!/usr/bin/env python3
"""Exact checks for PROOF.md. Only the Python standard library is needed.

1. Builds the 16-vertex complex K of Section 3, checks condition (1) and its f-vector.
2. Builds the lattice of Theorem 1 with 784 atoms and checks from the definition
   that it is a graded lattice in which every interval has alternating sum zero.
3. Compares it with the cyclic polytope C(5,117).
4. Builds the surfaces X of Section 4 for small m and checks the counts of Lemma 5.
5. Evaluates explicit counterexamples from Section 5 in several dimensions.
"""
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Run this program without -O. Its checks are assertions, which -O removes.")


# ---------------------------------------------------------------- 1. the complex K
def times(a, b):
    """Product in F_2[t]/(t^4+t+1), elements written as 4-bit integers."""
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 16:
            a ^= 0b10011
        b >>= 1
    return r


def fifth_power(x):
    y = times(x, x)
    return times(times(y, y), x)


def orbit(s):
    return {tuple(sorted(times(a, x) ^ b for x in s))
            for a in range(1, 16) for b in range(16)}


roots = tuple(x for x in range(16) if x and fifth_power(x) == 1)
first, second = orbit(roots), orbit((0, 1, 2, 4, 8))
assert (len(roots), len(first), len(second)) == (5, 48, 240)
facets = sorted(first | second)
assert len(facets) == 288


def closure(tops):
    levels = [set() for _ in range(len(tops[0]))]
    for s in tops:
        for r in range(1, len(s) + 1):
            levels[r - 1].update(combinations(s, r))
    return levels


def star_sums(levels):
    """For every nonempty face x: the sum of (-1)^dim y over all faces y containing x."""
    total = {}
    for dim, level in enumerate(levels):
        for y in level:
            for r in range(1, len(y) + 1):
                for x in combinations(y, r):
                    total[x] = total.get(x, 0) + (-1) ** dim
    return total


K = closure(facets)
fK = [len(level) for level in K]
assert fK == [16, 120, 560, 720, 288]
assert set(star_sums(K).values()) == {1}
chi = sum((-1) ** i * n for i, n in enumerate(fK))
assert chi == 24
print("K: f =", fK, " Euler characteristic", chi)

# ---------------------------------------------------------------- 2. the lattice
k = 2 * chi + 1
pairs = list(combinations(range(k), 2))[:-2]
assert len(pairs) == k * chi - 2 == 1174


def copy(a, s):
    return frozenset(16 * a + x for x in s)


unused = [iter(facets) for _ in range(k)]
merged = []
for a, b in pairs:
    merged.append((copy(a, next(unused[a])), copy(b, next(unused[b]))))
rank = {frozenset(): 0}
for a in range(k):
    for dim in range(4):
        for s in K[dim]:
            rank[copy(a, s)] = dim + 1
    for s in unused[a]:
        rank[copy(a, s)] = 5
for s, t in merged:
    assert not s & t
    rank[s | t] = 5
TOP = 6
f = [0] * 7
for r in rank.values():
    f[r] += 1
f = f[1:6]
assert f == [784, 5880, 27440, 35280, 12938]

# Meets. Every element is a simplex inside one copy or a merged facet, and all subsets
# of a simplex are elements, so only pairs of merged facets need a check.
for s, t in merged:
    for x in (s, t):
        assert all(frozenset(y) in rank for r in range(5) for y in combinations(x, r))
owners = [s | t for s, t in merged]
at = {}
for i, F in enumerate(owners):
    for x in F:
        at.setdefault(x, []).append(i)
common = {}
for x, L in at.items():
    for i, j in combinations(L, 2):
        common.setdefault((i, j), set()).add(x)
assert all(frozenset(c) in rank for c in common.values())


# Alternating sums over all intervals. below(y) lists the elements x <= y.
def below(y, parts):
    out = {frozenset(), y}
    for p in parts:
        for r in range(1, len(p) + 1):
            if r < len(p) or p == y:
                out.update(map(frozenset, combinations(p, r)))
    return out


parts = {y: (tuple(y),) for y in rank}
for s, t in merged:
    parts[s | t] = (tuple(s), tuple(t))
upper = {x: 1 for x in rank}                       # the top contributes (-1)^6
simplex_done = set()
for y, r in rank.items():
    low = below(y, parts[y])
    assert all(x in rank for x in low)
    for x in low:
        upper[x] += (-1) ** r
    if len(parts[y]) == 2 or len(y) not in simplex_done:   # all simplices of one size look alike
        for x in low:
            if x != y:
                assert sum((-1) ** rank[z] for z in low if x <= z) == 0
        if len(parts[y]) == 1:
            simplex_done.add(len(y))
        # graded: every element below y other than y lies under one of rank r-1
        for x in low:
            if x != y:
                assert any(rank[z] == r - 1 and x <= z for z in low)
assert set(upper.values()) == {0}
covered = {x for y, r in rank.items() if r == 5 for x in below(y, parts[y])}
assert len(covered) == len(rank)
print("lattice of rank 6: f =", f, " all intervals Eulerian")


# ---------------------------------------------------------------- 3. cyclic polytopes
def cyclic(d, n):
    """f-vector of C(d,n) from its h-vector."""
    h = [comb(n - d - 1 + min(i, d - i), min(i, d - i)) for i in range(d + 1)]
    return [sum(comb(d - i, j - i) * h[i] for i in range(j + 1)) for j in range(1, d + 1)]


c = cyclic(5, 117)
assert c[4] == 114 * 113 == 12882 <= f[4] and c[1] == comb(117, 2) == 6786 > f[1]
assert cyclic(5, 118)[4] > f[4]
print("C(5,117): f =", c, " so f4 is not larger, but f1 is")


# ---------------------------------------------------------------- 4. the surfaces X
def surface(m):
    tri = set()
    for x in range(2 ** m):
        for i in range(m):
            p, q = 1 << i, 1 << (i + 1) % m
            if not x & p and not x & q:
                tri.add(tuple(sorted((x, x | p, x | p | q))))
                tri.add(tuple(sorted((x, x | q, x | p | q))))
    return closure(sorted(tri))


def lemma5(m):
    v, e, t = 2 ** m, 3 * m * 2 ** (m - 2), m * 2 ** (m - 1)
    M = [v * v, 2 * v * e, 2 * v * t + e * e, 2 * e * t, t * t]
    x = (v - e + t) ** 2
    assert x == sum((-1) ** i * n for i, n in enumerate(M)) and x >= 2 and M[4] >= 2 * x
    copies = 2 * x + 1
    return [copies * n for n in M[:4]] + [copies * (M[4] - x) + 2]


for m in range(5, 9):
    X = surface(m)
    assert [len(level) for level in X] == [2 ** m, 3 * m * 2 ** (m - 2), m * 2 ** (m - 1)]
    assert set(star_sums(X).values()) == {1}
for m in range(5, 60):
    L = lemma5(m)
    assert m * L[1] <= 8 * L[4] and L[0] <= L[1] and max(L[2], L[3]) <= 5 * L[4]
    assert L[0] - L[1] + L[2] - L[3] + L[4] == 2
print("surfaces for m = 5..8 and the counts of Lemma 5 for m < 60 are correct")


# ---------------------------------------------------------------- 5. more dimensions
def product(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def example(d):
    a = 1 if d % 2 else 2
    b, s = (d - 5 * a) // 2, d // 2
    m = 5
    while True:
        F = [1]
        for _ in range(a):
            F = product(F, [1] + lemma5(m))
        for _ in range(b):
            F = product(F, [1, 8 * m, 8 * m])
        lo, hi = d + 1, d + 2
        while cyclic(d, hi)[d - 1] <= F[d]:
            lo, hi = hi, 2 * hi
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if cyclic(d, mid)[d - 1] <= F[d] else (lo, mid)
        if F[s] < comb(lo, s):
            return m, 8 * m, F[s] / comb(lo, s)
        m += 1


for d in (5, 7, 9, 10, 11, 12, 13, 14):
    m, p, q = example(d)
    print("d = %2d: m = %d, p = %d, f_%d(L) / f_%d(C(d,n)) = %.3f" % (d, m, p, d // 2 - 1, d // 2 - 1, q))
print("all checks passed")
