"""Exact checks for LINEAR.md (standard library only)."""
import itertools, random
from fractions import Fraction as Q
from math import gcd, lcm

def primes(n):
    out, d = [], 2
    while d * d <= n:
        while n % d == 0:
            out.append(d); n //= d
        d += 1
    return sorted(set(out + ([n] if n > 1 else [])))

def val(n, l):
    e = 0
    while n % l == 0:
        n //= l; e += 1
    return e

def rank(rows):
    rows, r = [[Q(x) for x in row] for row in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                q = rows[i][c] / rows[r][c]
                rows[i] = [x - q * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r

def data(kappa, g):
    mu = kappa - 1
    N = 2 * mu.denominator
    b = [1]
    while len(b) < g:
        L = N * N * lcm(*b)
        b = [L] + [L + x for x in b]
    b.sort()
    # Exponents of the primes dividing some difference decide everything in Lemma 2.
    z = []
    for x in b:
        y, rest = 1, x
        for l in small_primes(b, N):
            e = val(rest, l); y *= l ** (e // 2)
        # Primes outside this list divide exactly one b_i and are left in w.
        z.append(y)
    w = [x // y for x, y in zip(b, z)]
    return mu, N, b, z, w

def small_primes(b, N):
    s = set(primes(N))
    for i, j in itertools.combinations(b, 2):
        s |= set(primes(j - i))
    return sorted(s)

def odd_integers(kappa, b, z, w):
    """The numbers e_ij of the note, or None if some sigma_ij is not an odd integer."""
    mu, g, e = kappa - 1, len(b), {}
    for i, j in itertools.permutations(range(g), 2):
        s = -(b[i] + b[j] + mu * (z[i] * w[j] + w[i] * z[j])) / Q(b[i] - b[j])
        if s.denominator != 1 or s.numerator % 2 == 0:
            return None
        e[i, j] = (s.numerator + 1) // 2
    return e

def lemma(kappa, g):
    mu, N, b, z, w = data(kappa, g)
    for i, j in itertools.combinations(range(g), 2):
        assert b[j] - b[i] == gcd(b[i], b[j])
        for l in primes(N):
            assert abs(val(b[i], l) - val(b[j], l)) >= 2 * val(N, l)
    e = odd_integers(kappa, b, z, w)
    assert e and all(e[i, j] + e[j, i] == 1 for i, j in e)
    C = [[-kappa * b[i] if i == j else Q(e[i, j] * (b[i] - b[j])) for j in range(g)] for i in range(g)]
    assert C == [[-b[j] - mu / 2 * (z[i] * w[j] + w[i] * z[j]) for j in range(g)] for i in range(g)]
    assert rank(C) <= 3
    print("lemmas: kappa", kappa, "terms", g, "max|e|", max(map(abs, e.values())), "rank C", rank(C))

def small_data(kappa, g, top):
    """Small labels with e_ij in [-top+1, top], found by search, to keep the matrix small."""
    pairs = [(z * w, z, w) for z in range(1, 25) for w in range(1, 25)]
    def extend(chosen):
        if len(chosen) == g:
            return chosen
        for c in pairs:
            if chosen and c[0] <= chosen[-1][0]:
                continue
            new = chosen + [c]
            e = odd_integers(kappa, *zip(*new)) if len(new) > 1 else {}
            if e is not None and all(abs(2 * v - 1) <= 2 * top - 1 for v in e.values()):
                found = extend(new)
                if found:
                    return found
    found = extend([])
    if found:
        b, z, w = map(list, zip(*found))
        return b, z, w, odd_integers(kappa, b, z, w)

def pattern(h, k):
    """T and disjoint one-way supports A_1..A_k on words, T random elsewhere."""
    d = 4 ** h
    pts = list(itertools.product(range(d), repeat=k))
    def R(x, y):
        return all((y // 4 ** c - x // 4 ** c) % 4 in (0, 1) for c in range(h))
    V = len(pts)
    A = [[[0] * V for _ in range(V)] for _ in range(k)]
    T = [[0] * V for _ in range(V)]
    for p in range(V):
        for q in range(p):
            diff = [t for t in range(k) if pts[p][t] != pts[q][t]]
            a, c = (p, q) if random.random() < .5 else (q, p)
            if len(diff) == 1:
                t = diff[0]
                f, r = R(pts[p][t], pts[q][t]), R(pts[q][t], pts[p][t])
                assert not (f and r)
                if f: a, c = p, q
                if r: a, c = q, p
                if f or r: A[t][a][c] = 1
            T[a][c] = 1
    return V, T, A

def matrix(alpha, beta, g, h, top):
    kappa = Q(alpha + beta, alpha - beta)
    mu, found = kappa - 1, small_data(kappa, g, top)
    if not found:
        print("matrix: f", (alpha, beta), "terms", g, "no small labels"); return
    b, z, w, e = found
    V, T, A = pattern(h, max(1, max(e.values()) - 1))
    s = [(b[-1] + 1) ** i for i in range(V)]
    I = lambda x, y: int(x == y)
    E = {}
    for (i, j), v in e.items():
        if v >= 1:
            E[i, j] = [[T[x][y] + I(x, y) - sum(A[t][x][y] for t in range(v - 1)) for y in range(V)] for x in range(V)]
            E[j, i] = [[1 - E[i, j][y][x] for y in range(V)] for x in range(V)]
    for i in range(g): E[i, i] = T
    assert all(v in (0, 1) for m in E.values() for r in m for v in r)
    idx = [(i, x) for i in range(g) for x in range(V)]
    lab = {(i, x): b[i] * s[x] for i, x in idx}
    assert len(set(lab.values())) == g * V
    f = lambda x, y: alpha * x + beta * y
    M = [[0 if u == v else (f(lab[u], lab[v]) if E[u[0], v[0]][u[1]][v[1]] else f(lab[v], lab[u])) for v in idx] for u in idx]
    assert all(M[r][c] == M[c][r] for r in range(len(idx)) for c in range(r))
    # The identity in Proposition 3, entry by entry.
    for r, (i, x) in enumerate(idx):
        for c, (j, y) in enumerate(idx):
            v = b[i] * s[x] * T[x][y] - b[j] * (T[x][y] + I(x, y)) * s[y] - mu / 2 * (z[i] * w[j] + w[i] * z[j]) * I(x, y) * s[x]
            if i != j:
                n = e[i, j]
                F = (-sum(A[t][x][y] + I(x, y) for t in range(n - 1)) if n >= 1
                     else sum(A[t][y][x] + I(x, y) for t in range(-n)))
                assert E[i, j][x][y] == T[x][y] + n * I(x, y) + F
                v += b[i] * s[x] * F - b[j] * F * s[y]
            assert M[r][c] == (alpha - beta) * v + alpha * b[j] * s[y] + beta * b[i] * s[x]
    print("matrix: f", (alpha, beta), "b", b, "e", sorted(e.values()), "identity holds, order", g * V)

random.seed(1)
for kappa in (Q(1), Q(2), Q(1, 2), Q(3), Q(1, 3), Q(2, 3), Q(3, 2), Q(-1), Q(-5, 4), Q(7, 6)):
    for g in (2, 3, 4):
        lemma(kappa, g)
for a, c in ((1, 0), (3, 1), (3, -1), (1, 3), (2, 1), (5, -1), (-1, 5), (5, 1)):
    matrix(a, c, 2, 1, 4)
matrix(1, 0, 2, 2, 2)
matrix(1, 0, 3, 1, 4)
for a, c in ((3, 1), (3, -1), (5, -1)):
    matrix(a, c, 3, 1, 4)
print("all checks passed")
