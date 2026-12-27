"""Sample check of Theorem 2 on random level algebras in three variables over
the field with p elements. It proves nothing beyond the algebras it draws.

Usage: check.py p seed seconds     p prime, seconds finite and positive
       check.py --control          a false Hilbert function, must exit with 1

Failures raise SystemExit, so python -O does not switch the checks off."""
import random, sys, time
from math import comb, isfinite


def fail(message):
    raise SystemExit('FAILED: ' + message)


def arguments(argv):
    if len(argv) != 3:
        fail('usage: check.py p seed seconds')
    try:
        p, seed, limit = int(argv[0]), int(argv[1]), float(argv[2])
    except ValueError:
        fail('p and seed must be integers and seconds a number')
    if p < 2 or any(p % q == 0 for q in range(2, min(p, int(p**.5) + 2))):
        fail(f'{p} is not a prime')
    if not (isfinite(limit) and limit > 0):
        fail('seconds must be finite and positive')
    return p, seed, limit


def mons(d): return [(a, b, d-a-b) for a in range(d+1) for b in range(d+1-a)]
M = {d: mons(d) for d in range(16)}
def rank(rows):
    piv = {}
    for r in rows:
        r = [x % p for x in r]
        for c, q in piv.items():
            if r[c]:
                f = r[c]; r = [(x-f*y) % p for x, y in zip(r, q)]
        c = next((j for j, x in enumerate(r) if x), None)
        if c is not None:
            inv = pow(r[c], -1, p); piv[c] = [x*inv % p for x in r]
    return len(piv)
def functional(e):
    kind = rnd.randrange(4); F = {}
    if kind == 0:
        for m in rnd.sample(M[e], rnd.randint(1, min(6, len(M[e])))): F[m] = rnd.randrange(1, p)
    elif kind == 1:
        for _ in range(rnd.randint(1, 12)):
            P = [rnd.randrange(p) for _ in range(3)]; c = rnd.randrange(1, p)
            for m in M[e]:
                F[m] = (F.get(m, 0)+c*pow(P[0], m[0], p)*pow(P[1], m[1], p)*pow(P[2], m[2], p)) % p
    elif kind == 2:
        for m in M[e]: F[m] = rnd.randrange(p)
    else:
        s = rnd.randint(1, e)
        for m in M[e]:
            if m[0] < s and m[1] < max(1, e-s): F[m] = rnd.randrange(p)
    return F
def hilbert(Fs, e):
    h = []
    for i in range(e+1):
        cols = M[e-i]
        h.append(rank([[F.get((u[0]+v[0], u[1]+v[1], u[2]+v[2]), 0) for F in Fs for v in cols] for u in M[i]]))
    return h
def oseq(d):
    if d[0] != 1 or min(d) < 0: return False
    for i in range(1, len(d)-1):
        a, g, j = d[i], 0, i
        while a > 0:
            u = j
            while comb(u+1, j) <= a: u += 1
            a -= comb(u, j); g += comb(u+1, j+1); j -= 1
        if d[i+1] > g: return False
    return True
def violation(h):
    """Name the conclusion of Theorem 2 that h violates, or return None."""
    e = len(h)-1; m = (e+1)//2
    if any(h[i] > h[j] for i in range(e+1) for j in range(i, e-i+1)):
        return 'h_i <= h_j for i <= j <= e-i'
    if not oseq([1]+[h[i]-h[i-1] for i in range(1, m+1)]):
        return 'the first differences form an O-sequence'
    return None


def verify(h, data=None):
    broken = violation(h)
    if broken:
        fail(f'{broken}, h={h}, functionals={data}')


# The first satisfies h_i <= h_j and fails for the differences. The second fails for h_i <= h_j.
FALSE = ([1, 3, 6, 9, 10, 11, 13, 13, 11, 10, 9, 6, 3], [1, 3, 6, 5, 6, 5, 2])
if sys.argv[1:] == ['--control']:
    verify(FALSE[0])
    raise SystemExit(0)
p, seed, limit = arguments(sys.argv[1:])
if [violation(h) for h in FALSE].count(None) or violation([1, 3, 6, 6, 3, 1]):
    fail('the test does not separate the control sequences')
rnd = random.Random(seed)
t0 = time.time(); n = 0; seen = set()
while time.time()-t0 < limit:
    e = rnd.randint(2, 9); Fs = [functional(e) for _ in range(rnd.randint(1, 5))]
    h = hilbert(Fs, e)
    if h[0] != 1: continue
    verify(h, Fs); n += 1; seen.add(tuple(h))
if not n:
    fail('no algebra was completed in the given time')
print(f'p={p} seed={seed}: sample of {n} random algebras with {len(seen)} Hilbert functions, no failure')
