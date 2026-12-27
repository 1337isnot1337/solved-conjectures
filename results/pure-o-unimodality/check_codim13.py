"""Checks for PROOF.md and for the examples in CODIMENSION.md. Standard library only, exact arithmetic.

The example with thirteen variables is verified completely. The other parts recompute
the finite tables and inequalities of the lower bound, and test Proposition 4 and
Lemma 5 on all sets in three variables. The proof does not rely on these runs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as cwr, product


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)
    print("ok:", what)


def must(ok, what=""):
    if not ok:
        raise SystemExit(f"FAILED: {what}")


def mono(*v):
    return tuple(sorted(v))


def down(G):
    """Divisors with degree one less of the monomials in G."""
    return {m[:i] + m[i + 1:] for m in G for i in range(len(m))}


def subsets(X, start=0):
    X = list(X)
    return (set(c) for k in range(start, len(X) + 1) for c in combinations(X, k))


# Section 1. The example.
a = [f"a{i}" for i in range(1, 6)]
points = [p for p in product(range(3), repeat=2) if p != (0, 0)]
y = {p: "y%d%d" % p for p in points}
S = {m for m in cwr(a, 4) if m.count("a5") <= 2}
S |= {mono(y[p], y[p], y[q], y[q]) for p in points for q in points
      if (p[0] + q[0]) % 3 == (p[1] + q[1]) % 3 == 0}
for i, (d0, d1) in enumerate([(1, 0), (0, 1), (1, 1), (1, 2)]):
    for p in product(range(3), repeat=2):
        line = {((p[0] + k * d0) % 3, (p[1] + k * d1) % 3) for k in range(3)}
        if (0, 0) not in line:
            S.add(mono(a[i], *(y[q] for q in line)))
h = [len(S)]
D = S
while D != {()}:
    D = down(D)
    h.append(len(D))
need(h[::-1] == [1, 13, 75, 74, 77], "Section 1: h-vector (1,13,75,74,77)")


# The two examples in CODIMENSION.md.
def vector(S):
    h = [len(S)]
    while S != {()}:
        S = down(S)
        h.append(len(S))
    return h[::-1]


need(vector({mono(*m) for m in cwr("abc", 6)} | {mono(*"aaabbx"), mono(*"abcxxy")}) == [1, 5, 14, 25, 29, 28, 30]
     and vector({mono(*m) for m in cwr("abc", 5)} | {mono(*"aabbx"), mono(*"acxyz")}) == [1, 6, 16, 23, 22, 23],
     "CODIMENSION.md: (1,5,14,25,29,28,30) and (1,6,16,23,22,23)")

# Table 1, Lemma 1 and inequality (3).
TYPES = [mono(*w) for w in ("xyzt", "xxyz", "xxyy", "xxxy", "xxxx")]


def lost(w, J):
    """All quadrics u | w such that every cubic between u and w lies in J."""
    C = down({w})
    return {u for u in down(C) if all(m in J for m in C if u in down({m}))}


def wt(U):
    return sum(F(5, 2) if u[0] == u[1] else F(3) for u in U)


zero = []
for w in TYPES:
    for J in subsets(down({w}), 1):
        UJ = lost(w, J)
        must(2 * len(UJ) <= 3 * len(J))
        for U in subsets(UJ):
            L = 5 * len(J) - 2 - wt(U)
            must(L >= 0)
            for G in subsets(J):
                must(2 * (len(G) - len(down(G) & U)) <= L)
                if len(U) >= len(J):
                    must(len(down(G) & U) >= len(G))
need(True, "Table 1: 2|U(J)| <= 3|J|, and (3) for all w, J, U, G")

# Table 2. Inner variables a, b, e. Outer variables x, y, z, t.
INNER = set("abe")


def charge(u):
    k = sum(v in INNER for v in u)
    if k == 1:
        return 6
    if k == 0:
        return 5 if u[0] == u[1] else 3
    return 2 if u[0] == u[1] else 0


TABLE2 = {"abey": [0, 6, 18], "aaby": [6, 12], "aaay": [6], "abyz": [0, 6, 15, 27],
          "aayz": [3, 9, 17], "abyy": [0, 6, 17], "aayy": [5, 13], "ayzt": [0, 6, 18, 27],
          "ayyz": [6, 12, 20], "ayyy": [6, 11], "xyzt": [0, 3, 9, 18], "yyzt": [3, 6, 14],
          "yyzz": [5, 13], "yyyz": [3, 8], "yyyy": [5]}
for w, row in TABLE2.items():
    w = mono(*w)
    C = down({w})
    T = [m for m in C if not set(m) <= INNER]
    old = down(C - set(T))
    got = []
    for j in range(1, len(T) + 1):
        got.append(max(sum(charge(u) for u in down(C) if u not in old
                           and all(m in J for m in T if u in down({m})))
                       for J in combinations(T, j)))
    must(got == row and all(c <= 7 * j - 1 for j, c in enumerate(row, 1)), w)
need(True, "Table 2: all fifteen rows, each at most 7|J|-1")

# Loads in Lemma 2.
N = range(2, 13)
need(all(F(9, n) + F(n, 3) <= F(31, 6) for n in N)
     and all(F(8, n) + 1 + F(n - 2, 3) <= 5 for n in N)
     and all(F(5, n) + 1 + F(n - 1, 2) < 7 for n in N)
     and all(F(11, n) + 1 + F(n - 2, 3) <= F(13, 2) for n in N)
     and all(F(12, n) + 1 + F(n - 2, 3) <= 7 for n in N)
     and all(F(6, n) + 1 + F(n - 1, 2) <= 7 for n in N)
     and all(F(8, n) + F(1, 2) + F(n - 1, 3) < 5 for n in range(2, 8))
     and all(F(15, n) + 1 + F(n - 3, 4) <= 6 for n in range(3, 13)),
     "Lemma 2: loads for general X(m)")

OUT = set("yztuvrs")
over = {}
for X in combinations(sorted(INNER | {"c", "d"} | OUT), 2):
    m, load = mono("a", "y", "z"), F(0)
    for u in down({m}):
        rest = next(v for v in m if mono(v, *u) == m)
        load += F(charge(u), len(set(X) | {rest}))
    for v in X:
        load += F(1, sum(any(k in OUT for k in c) for c in down({mono(v, *m)})))
    if load > 7:
        over[X] = load
need(over == {("y", "z"): F(23, 3), ("a", "y"): F(43, 6), ("a", "z"): F(43, 6)},
     "Lemma 2: the only loads above 7 for X(ayz) of size two")
need([175 - 7 * j + k for j, k in enumerate((0, 5, 9, 12, 14, 15))]
     == [175, 173, 170, 166, 161, 155], "Lemma 2: final contradiction, 155 > 153")

# Lemma 6. Edge sets on a vertices in which every vertex misses at most a-4 edges.


def best(a):
    """Largest 3a+2g-5b for each b, where g counts the cubics all of whose quadrics
    are present."""
    quad = list(cwr(range(a), 2))
    cub = [set(down({m})) for m in cwr(range(a), 3)]
    out = {}

    def rec(i, miss, deg):
        if i == len(quad):
            g = sum(not (c & miss) for c in cub)
            b = len(quad) - len(miss)
            out[b] = max(out.get(b, -10**9), 3 * a + 2 * g - 5 * b)
            return
        rec(i + 1, miss, deg)
        u = quad[i]
        if all(deg[v] < a - 4 for v in set(u)):
            for v in set(u):
                deg[v] += 1
            rec(i + 1, miss | {u}, deg)
            for v in set(u):
                deg[v] -= 1
    rec(0, frozenset(), [0] * a)
    return out


need(best(4) == {10: 2}, "Lemma 6: four vertices")
five = best(5)
need(five[15] == 10 and five[14] == 5 and max(v for b, v in five.items() if b < 14) == 0,
     "Lemma 6: five vertices")
six = best(6)
need(six[17] >= 1 and max(v for b, v in six.items() if b < 17) <= 0, "Lemma 6: six vertices")
need(21 - F(5, 3) * 14 < 0, "Lemma 6: seven vertices without loops")

# Section 6, Case 3. All values of a', delta and b' in twelve variables.
for a1 in range(3, 12):
    for d in range(4, a1 + 2):
        for e in (0, 1):
            if d - e > a1:
                continue
            low = -(-(4 * a1 - d + e) // 2)
            for b1 in range(low, a1 * (a1 + 1) // 2 + 1):
                tau = min(b1 + e * d, d * (d + 1) // 2)
                must(3 * b1 + 5 * d - 3 * a1 - 3 - 2 * tau > 0)
need(True, "Section 6: D > 0 for all parameters")

# Section 7. Numbers.


def lam_union(k):
    """3c-2p for all cubics and quadrics on two quadruples that share k variables."""
    A, B = range(4), range(4 - k, 8 - k)
    c = len(set(cwr(A, 3)) | set(cwr(B, 3)))
    p = len(set(cwr(A, 2)) | set(cwr(B, 2)))
    return c, 3 * c - 2 * p


need([lam_union(k) for k in (0, 1, 2)] == [(40, 80), (39, 79), (36, 74)] and lam_union(3)[0] == 30,
     "Section 7.4: two full quadruples")
need(F(17, 2) * 14 - F(65, 2) + F(3, 2) == 88 and F(17, 2) * 17 - 39 + F(3, 2) == 107
     and F(17, 2) * 15 - F(91, 2) + F(3, 2) > 75 and F(21, 2) * 8 > 75, "Section 7.1: numbers")
need(3 * 17 + 2 * 65 - 5 * 36 - 3 == -2 and 3 * 10 + 2 * 35 - 5 * 20 - 2 == -2, "Section 7: omega = -2")
need(min(10 * 4 + 12 * 3, 7 * 12, 6 * 13, 3 * 28 - 2 * 15 + 32, 74 + 2, 74 + 22) > 75,
     "Sections 7.4 to 7.6: all bounds for lambda exceed 75")


# Proposition 4 and formula 7.2 on all sets of quartics in three variables.
def stats(S):
    C = down(S)
    P = down(C)
    sq = sum(u[0] == u[1] for u in P)
    return C, P, 3 * len(P) + 2 * len(S) - 5 * len(C) - F(sq, 2)


Q3 = list(cwr("xyz", 4))
worst = {False: F(-99), True: F(-99)}
for mask in range(1, 1 << len(Q3)):
    S = [q for i, q in enumerate(Q3) if mask >> i & 1]
    C, P, om = stats(S)
    R = S
    while R:
        cnt = Counter(m for q in R for m in down({q}))
        keep = [q for q in R if all(cnt[m] > 1 for m in down({q}))]
        if len(keep) == len(R):
            break
        # a quartic with a private cubic lies in no robust subset
        R = keep
    worst[bool(R)] = max(worst[bool(R)], om)
    if mask % 7 == 0 and all(v + v in {"".join(u) for u in P} for v in {v for q in S for v in q}):
        total = F(0)
        for x in {v for q in S for v in q}:
            B = {u for u in down(C) if mono(x, *u) in C}
            A = {v for v in "xyz" if mono(x, v) in P}
            loops = sum(u[0] == u[1] for u in B)
            d = sum(mono(x, x, v) in C for v in "xyz")
            total += len(B) - len(A) - F(loops, 2) + F(3 * d, 2) + ((x,) * 3 in C) - 1
        must(total == 3 * len(C) - 2 * len(P))
need(worst[False] <= 0 and worst[True] <= F(-3, 2),
     f"Proposition 4 for all {2**15 - 1} sets in three variables, maxima {worst[False]} and {worst[True]}")
print("all checks passed")
