"""Sanity checks for two finite ingredients of PROOF.md. The proof does not depend on them.

1. Section 4: short arcs of Z_p, their intersections, the lift (1) and the rule (2) for push,
   for all coprime p, q with 2 < p/q < 3 and p <= PMAX, by exhaustive enumeration.
2. Lemma 5: for some small graphs H, chi_c(H) is computed as the least p/q with p <= |V(H)| and
   H -> K_{p/q}; every r-circular colouring with positions in (1/(2p))Z has a directed tight cycle.
Prints OK at the end; exits with status 1 if a check fails.
"""
from fractions import Fraction
from math import gcd
import sys

PMAX = 17

def need(cond, msg):
    if not cond:
        print("FAILED:", msg); sys.exit(1)

def arcs(p, a):
    return [(s, l) for s in range(p) for l in range(1, a + 1)]

def pts(p, A):
    return [(A[0] + i) % p for i in range(A[1])]

def push(p, q, A, B):
    """push_{A,B} as a dict s -> index in B (or None for infinity), or None if there is no adjacent pair."""
    for i, x in enumerate(pts(p, A)):
        for j, y in enumerate(pts(p, B)):
            d = (y - x) % p
            if q <= d <= p - q:
                lo_a = 0 - i          # integer lift of the first element of A, x0 = 0
                lo_b = d - j          # integer lift of the first element of B, y0 = d
                out = {}
                for k in range(A[1]):
                    t = lo_a + k + q
                    out[k] = 0 if t <= lo_b else (t - lo_b if t <= lo_b + B[1] - 1 else None)
                return out
    return None

def part1():
    n = 0
    for p in range(5, PMAX + 1):
        for q in range(1, p):
            if gcd(p, q) != 1 or not 2 * q < p < 3 * q:
                continue
            a = p - 2 * q + 1
            AR = arcs(p, a)
            sets = {frozenset(pts(p, A)) for A in AR}
            for A in AR:
                PA = pts(p, A)
                for B in AR:
                    PB = pts(p, B)
                    I = frozenset(PA) & frozenset(PB)
                    need(not I or I in sets, ("intersection", p, q, A, B))
                    f, g = push(p, q, A, B), push(p, q, B, A)
                    need((f is None) == (g is None), ("push", p, q, A, B))
                    if f is None:
                        continue
                    for i, x in enumerate(PA):
                        if f[i] not in (None, 0):
                            need(PB[f[i]] == (x + q) % p, ("value", p, q, A, B, i))
                        for j, y in enumerate(PB):
                            adj = q <= (y - x) % p <= p - q
                            rule = (f[i] is not None and j >= f[i]) and (g[j] is not None and i >= g[j])
                            need(adj == rule, ("rule (2)", p, q, A, B, i, j))
                            n += 1
    print("part 1:", n, "pairs checked, p <=", PMAX)

def homs(E, n, m, ok):
    """All maps f: [n] -> Z_m with f(0) = 0 and ok(f(v) - f(u)) on the edges."""
    nb = [[u for u in range(v) if (u, v) in E or (v, u) in E] for v in range(n)]
    f = [0] * n
    def rec(v):
        if v == n:
            yield tuple(f); return
        for c in ([0] if v == 0 else range(m)):
            if all(ok((c - f[u]) % m) for u in nb[v]):
                f[v] = c
                yield from rec(v + 1)
    yield from rec(0)

def has_cycle(n, arcs_):
    out = {v: [w for u, w in arcs_ if u == v] for v in range(n)}
    alive = set(range(n))
    while True:
        dead = {v for v in alive if not any(w in alive for w in out[v])}
        if not dead:
            return bool(alive)
        alive -= dead

def part2():
    cyc = lambda n: {(i, (i + 1) % n) for i in range(n)}
    graphs = {
        "C5": (5, cyc(5), Fraction(5, 2)), "C7": (7, cyc(7), Fraction(7, 3)), "K4": (4, {(i, j) for j in range(4) for i in range(j)}, Fraction(4)),
        "C8+04+26": (8, cyc(8) | {(0, 4), (2, 6)}, None), "K_{8/3}": (8, cyc(8) | {(i, i + 4) for i in range(4)}, Fraction(8, 3)),
        "W5": (6, cyc(5) | {(i, 5) for i in range(5)}, Fraction(4)),
    }
    for name, (n, E, expect) in graphs.items():
        cand = sorted({Fraction(p, q) for p in range(2, n + 1) for q in range(1, p // 2 + 1)})
        r = next(x for x in cand if next(homs(E, n, x.numerator, lambda d, x=x: x.denominator <= d <= x.numerator - x.denominator), None))
        need(expect is None or r == expect, ("chi_c", name, r))
        m, w = 2 * r.numerator, 2 * r.denominator       # positions in Z_m, distance 1/r = w/m
        cnt = 0
        for f in homs(E, n, m, lambda d: w <= d <= m - w):
            cnt += 1
            tight = [(u, v) for a, b in E for u, v in ((a, b), (b, a)) if (f[v] - f[u]) % m == w]
            need(has_cycle(n, tight), ("Lemma 5", name, f))
        need(cnt > 0, name)
        print("part 2:", name, "chi_c =", r, "| colourings:", cnt, "| bound 1 - 2/chi_c =", 1 - 2 / r)

part1(); part2(); print("OK")
