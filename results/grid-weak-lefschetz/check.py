"""Check of the proof that nonsquare grids fail the weak Lefschetz property. Standard library only.

Part 1 compares the bound U with the forced value V for a range of (a, b, d).
Part 2 builds random grids over a large prime field and computes Hilbert functions by linear algebra.

usage: check.py | check.py --control
"""
import random, sys
from math import comb

P = 2147483647

def fail(m):
    print('FAIL:', m); sys.exit(1)

def dim3(n): return comb(n + 2, 2) if n >= 0 else 0      # forms of degree n in 3 variables
def dim4(n): return comb(n + 3, 3) if n >= 0 else 0      # forms of degree n in 4 variables

def split(a, d):
    q = (d - 1) // (a - 1); return q, d - (a - 1) * q

def coker(a, b, d, j):
    """c_j from the resolution of (F,G)^beta"""
    if j < d: return dim3(j)
    m = j - d + 1
    return (sum(dim3(j - a * (m - i) - b * i) for i in range(m + 1))
            - sum(dim3(j - a * (m - i) - b * (i + 1)) for i in range(m)))

def zeta(a, b, m, s):
    """bidegree (s,s) part of (f,g)^m, by counting pairs of basis elements with ord_x + ord_y >= m"""
    ox = [0] * (m + 1); oy = [0] * (m + 1)
    for e in range(s + 1):
        ox[min(e // a, m)] += 1; oy[min(e // b, m)] += 1
    return sum(ox[i] * oy[j] for i in range(m + 1) for j in range(m + 1) if i + j >= m)

def bounds(a, b, d):
    q, r = split(a, d); t = d + q - 1
    V = sum(coker(a, b, d, j) for j in range(t + 1))
    U = dim4(t - 2 * q) + sum(zeta(a, b, q - m, t - 2 * m) for m in range(q))
    return q, r, t, U, V

def part1(amax, bextra, dmax):
    n = 0
    for a in range(2, amax + 1):
        for b in range(a, 2 * a + bextra):
            for d in range(a, dmax + 1):
                q, r, t, U, V = bounds(a, b, d); n += 1
                if a == b and V - U != q * comb(a - r, 2): fail(f'square case {a} {d}: {V-U}')
                if b > a and V - U < q * comb(a - r + 1, 2): fail(f'a={a} b={b} d={d}: U={U} V={V}')
        for r in range(1, a):                            # the matching lemma
            for e in range(12):
                s = [(a - 1) * m + r for m in range(e + 1)]
                L = sorted([s[e] - e + 2 * u for u in range(e + 1)] * a, reverse=True)
                M = sorted(list(range(1, s[e] + 1)) + s[:e], reverse=True)
                if len(L) - len(M) != a - r or any(z > y for z, y in zip(M, L)): fail(f'matching {a} {r} {e}')
    print(f'inequality: {n} triples (a,b,d), no failure')

def monomials(v, n):
    if v == 1: return [(n,)]
    return [(i,) + m for i in range(n, -1, -1) for m in monomials(v - 1, n - i)]

def power(l, d):
    """coefficients of the d-th power of a linear form"""
    out = {}
    fact = [1] * (d + 1)
    for i in range(1, d + 1): fact[i] = fact[i - 1] * i
    for m in monomials(len(l), d):
        c = fact[d]
        for e in m: c //= fact[e]
        for x, e in zip(l, m): c = c * pow(x, e, P) % P
        if c: out[m] = c
    return out

def rank(rows, n):
    piv = {}
    for row in rows:
        row = row[:]
        for c in range(n):
            x = row[c]
            if not x: continue
            p = piv.get(c)
            if p is None:
                inv = pow(x, P - 2, P); piv[c] = [y * inv % P for y in row]; break
            row = [(y - x * z) % P for y, z in zip(row, p)]
        if len(piv) == n: break
    return len(piv)

def hilbert(forms, d, j):
    v = len(forms[0]); mons = monomials(v, j)
    if j < d: return len(mons)
    pos = {m: i for i, m in enumerate(mons)}; rows = []
    for pw in (power(l, d) for l in forms):
        for m in monomials(v, j - d):
            row = [0] * len(mons)
            for k, c in pw.items(): row[pos[tuple(x + y for x, y in zip(k, m))]] = c
            rows.append(row)
    return len(mons) - rank(rows, len(mons))

def part2(cases, rng, shift=0):
    print('  a  b  d |  t  h_A(t)  bound U  forced V | lost at the last map')
    for a, b, d in cases:
        q, r, t, U, V = bounds(a, b, d)
        xs = rng.sample(range(1, P), a); ys = rng.sample(range(1, P), b)
        grid = [(1, x, y, x * y % P) for x in xs for y in ys]
        u = [rng.randrange(P) for _ in range(3)]         # a random linear form, solved for x_4
        plane = [tuple((p[i] + u[i] * p[3]) % P for i in range(3)) for p in grid]
        h = [hilbert(grid, d, j) for j in range(t + 1)]
        c = [hilbert(plane, d, j) for j in range(t + 1)]
        if c != [coker(a, b, d, j) for j in range(t + 1)]: fail(f'cokernels {a} {b} {d}: {c}')
        if h[t] > U + shift: fail(f'h_A(t)={h[t]} is larger than {U + shift} for {a} {b} {d}')
        if b > a and not (c[t] > 0 and h[t] < V): fail(f'no failure of WLP for {a} {b} {d}')
        lost = c[t] - (h[t] - h[t - 1])
        print(f'{a:3}{b:3}{d:3} |{t:3}{h[t]:8}{U:9}{V:10} | {lost}')

if __name__ == '__main__':
    rng = random.Random(1)
    if sys.argv[1:] == ['--control']:                    # a bound that is too small must be refuted
        part2([(2, 3, 3)], rng, -1); sys.exit(0)
    if len(sys.argv) > 1: sys.exit(__doc__)
    part1(8, 6, 45)
    part2([(2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 4, 3), (2, 5, 4), (3, 3, 3), (3, 3, 4), (3, 4, 3), (3, 4, 4), (3, 4, 5),
           (3, 5, 4), (3, 6, 5), (4, 5, 4), (4, 5, 5), (4, 5, 6), (4, 6, 6), (5, 6, 5), (5, 6, 7)], rng)
    print('all checks passed')
