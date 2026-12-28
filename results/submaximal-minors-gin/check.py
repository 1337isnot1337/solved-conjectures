"""Check of the theorems on initial ideals of submaximal minors. Standard library only.

usage: check.py | check.py --control
"""
import itertools, random, sys
from math import comb

P = 2147483647

def fail(m):
    print('FAIL:', m); sys.exit(1)

def monomials(v, n):
    if v == 1: return [(n,)]
    return [(i,) + m for i in range(n, -1, -1) for m in monomials(v - 1, n - i)]

class Space:
    """row space over F_P in echelon form"""
    def __init__(self): self.piv = {}
    def reduce(self, row):
        row = list(row)
        for c in range(len(row)):
            if row[c] and c in self.piv:
                x = row[c]; row = [(y - x * z) % P for y, z in zip(row, self.piv[c])]
        return row
    def add(self, row):
        row = self.reduce(row)
        for c, x in enumerate(row):
            if x:
                inv = pow(x, P - 2, P); self.piv[c] = [y * inv % P for y in row]; return True
        return False

def product(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            k = tuple(i + j for i, j in zip(a, b)); out[k] = (out.get(k, 0) + x * y) % P
    return out

def linear(c):
    return {tuple(int(i == j) for i in range(len(c))): x % P for j, x in enumerate(c) if x % P}

class Quotient:
    """K[y_1..y_v]/J for an ideal J given by polynomials of one degree"""
    def __init__(self, v, gens, deg): self.v, self.gens, self.deg, self.cache = v, gens, deg, {}
    def level(self, j):
        if j not in self.cache:
            mons = monomials(self.v, j); pos = {m: i for i, m in enumerate(mons)}; S = Space()
            if j >= self.deg:
                for g in self.gens:
                    for m in monomials(self.v, j - self.deg):
                        row = [0] * len(mons)
                        for k, x in g.items(): row[pos[tuple(a + b for a, b in zip(k, m))]] = x
                        S.add(row)
                        if len(S.piv) == len(mons): break
                    if len(S.piv) == len(mons): break
            self.cache[j] = (mons, pos, S)
        return self.cache[j]
    def h(self, j):
        mons, _, S = self.level(j); return len(mons) - len(S.piv)
    def rank(self, form, s, j):
        """rank of multiplication by form^s from degree j to degree j+s"""
        mons, _, S = self.level(j); tm, pos, T = self.level(j + s); f = {(0,) * self.v: 1}
        for _ in range(s): f = product(f, linear(form))
        R = Space(); R.piv = dict(T.piv); r = 0
        for i, m in enumerate(mons):
            if i in S.piv: continue
            row = [0] * len(tm)
            for k, x in f.items(): row[pos[tuple(a + b for a, b in zip(k, m))]] = x
            r += R.add(row)
        return r

def initial(t, m, n):
    """main diagonal terms of the t-minors of an m x n matrix"""
    return [tuple(zip(r, c)) for r in itertools.combinations(range(m), t) for c in itertools.combinations(range(n), t)]

def specialize(gens, form, v):
    out = []
    for g in gens:
        p = {(0,) * v: 1}
        for cell in g: p = product(p, linear(form[cell]))
        if p: out.append(p)
    return out

def lefschetz(A, form, top):
    """weak and strong Lefschetz property for this linear form"""
    h = [A.h(j) for j in range(top + 2)]; weak = strong = True
    for j in range(top + 1):
        for s in range(1, top + 1 - j):
            if A.rank(form, s, j) != min(h[j], h[j + s]): strong = False; weak &= s > 1
    return h, weak, strong

def submaximal(n, power=None):
    """the special linear forms of the proof for t = n-1"""
    c = n - 2; form = {}
    for i in range(n):
        for k in range(n):
            form[i, k] = (1, i + 1, 0, 0) if i == k else (0, 0, 1, 0) if i == k + 1 else (0, 0, 0, 1) if k == i + 1 else (0, 0, 0, 0)
    A = Quotient(4, specialize(initial(n - 1, n, n), form, 4), n - 1)
    for j in range(2 * c + 2):                           # the ideal is (x,w,y)^(n-1) + (x,w,z)^(n-1)
        mons, _, S = A.level(j)
        inside = [a + b + max(p, q) >= n - 1 for a, b, p, q in mons]
        if len(S.piv) != sum(inside) or any(any(S.reduce([int(i == k) for i in range(len(mons))])) for k, x in enumerate(inside) if x):
            fail(f'specialized ideal for n={n} in degree {j}')
        if A.h(j) != sum(comb(e + 2, 2) for e in range(c + 1) if e <= j <= 2 * c - e): fail(f'Hilbert function n={n}')
    for e in range(c + 1):
        s = 2 * c - 2 * e if power is None else power
        if A.rank((0, 0, 1, 1), s, e) != comb(e + 3, 3): fail(f'n={n}: power {s} is not bijective in degree {e}')
    return [A.h(j) for j in range(2 * c + 1)]

def generic(t, m, n, rng, top):
    """in(I_t) modulo random linear forms, in h variables"""
    v = (m - t + 1) * (n - t + 1); form = {(i, k): [rng.randrange(P) for _ in range(v)] for i in range(m) for k in range(n)}
    A = Quotient(v, specialize(initial(t, m, n), form, v), t)
    return lefschetz(A, [rng.randrange(P) for _ in range(v)], top)

if __name__ == '__main__':
    rng = random.Random(1)
    if sys.argv[1:] == ['--control']:                     # a wrong power must not be bijective
        submaximal(4, 1); sys.exit(0)
    if len(sys.argv) > 1: sys.exit(__doc__)
    for n in range(3, 8): print(f'n={n}, t={n-1}: special forms, h = {submaximal(n)}')
    for t, m, n, top, want in [(2, 3, 3, 2, (1, 1)), (3, 4, 4, 4, (1, 1)), (2, 3, 4, 2, (1, 1)), (2, 3, 5, 2, (1, 1)), (3, 4, 5, 4, (1, 0))]:
        h, weak, strong = generic(t, m, n, rng, top); print(f't={t}, {m}x{n}: random forms, h = {h}, weak {weak}, strong {strong}')
        if h[-1] or (weak, strong) != tuple(map(bool, want)): fail('classification')
    print('all checks passed')
