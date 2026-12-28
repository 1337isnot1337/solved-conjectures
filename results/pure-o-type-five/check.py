"""Sample checks of the counting steps in the type-five proof.

Usage: check.py seconds seed      seconds finite and positive
       check.py --control         a corrupted count, must exit with 1

Failures raise SystemExit, so python -O does not switch the checks off.
The program proves nothing beyond the examples it draws. It takes random
monomials of one degree e in three variables. For every degree i it
recomputes, from the point sets themselves,
  * h_{i+1}-h_i = Z-T,  the defect identity 5P(m)-h_i = sum |E_j|,
  * T = sum (m+1-loss_j),  Z <= sum w_j,
  * 2|E_j| >= S_j^2/(j+2) whenever 2m < i,
and that the Hilbert function is unimodal for at most five monomials.
"""
import random, sys, time
from math import isfinite


def need(ok, what, data=None):
    if not ok:
        raise SystemExit(f'FAILED: {what} {data if data is not None else ""}')


P = lambda n: (n + 1) * (n + 2) // 2 if n >= 0 else 0

def triangle(M, i):
    a, b, c = M
    m = a + b + c - i
    return {(p, q, i - p - q) for p in range(a - m, a + 1) for q in range(b - m, b + 1) if i - p - q <= c}

def points(Ms, i):
    return {(p, q, i - p - q) for p in range(i + 1) for q in range(i + 1 - p)
            if any(p <= a and q <= b and i - p - q <= c for a, b, c in Ms)}

def draw(e, t):
    style = rng.random()
    out = set()
    while len(out) < t:
        if style < .5 or e < 12:
            p, q = sorted(rng.sample(range(e + 2), 2))
            M = (p, q - p - 1, e + 1 - q)
        else:
            base = [e // 3 + rng.randint(-e // 4, e // 4), e // 3 + rng.randint(-e // 4, e // 4)]
            M = (base[0], base[1], e - sum(base))
        if min(M) >= 0:
            out.add(M)
    return list(out)

def unimodal(h):
    falls = [i for i in range(1, len(h)) if h[i] < h[i - 1]]
    return not falls or all(h[i] <= h[i - 1] for i in range(falls[0], len(h)))

def verify(Ms, h):
    """Check one set of monomials with claimed counts h. Return steps and the least ratio."""
    e, t, steps, tight = sum(Ms[0]), len(Ms), 0, None
    need(h[e] == t and h[e + 1] == 0, 'top degree', (Ms, h))
    need(unimodal(h[:e + 1]), 'unimodality', (Ms, h))
    for i in range(e):
        m = e - i
        for perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            Ns = sorted((tuple(M[v] for v in perm) for M in Ms), key=lambda M: -M[2])
            Ui, Un = points(Ns, i), points(Ns, i + 1)
            Z = sum(u[2] == 0 for u in Un)
            T = sum((u[0], u[1], u[2] + 1) not in Un for u in Ui)
            need(h[i + 1] - h[i] == Z - T, "difference identity", (Ns, i))
            seen, total, losses, ws = set(), 0, 0, 0
            for j, M in enumerate(Ns, 1):
                D = triangle(M, i)
                need(len(D) == P(m), "triangle size", (Ns, i))
                E = {u for u in D if min(u) < 0 or u in seen}
                seen |= D
                top = {u for u in D if u[2] == M[2]}
                need(len(top) == m + 1, "top row", (Ns, i))
                loss = len(top & E)
                w = sum(u[2] == -1 and u[0] >= 0 and u[1] >= 0 for u in D)
                total += len(E); losses += loss; ws += w
                if 2 * m < i:
                    S = loss + w
                    need(2 * len(E) * (j + 2) >= S * S, "Lemma 4", (Ns, i, j))
                    if S:
                        r = 2 * len(E) * (j + 2) / (S * S)
                        tight = r if tight is None else min(tight, r)
            need(total == t * P(m) - h[i], "identity (2)", (Ns, i))
            need(T == t * (m + 1) - losses, "top row losses", (Ns, i))
            need(Z <= ws, "Lemma 3", (Ns, i))
            steps += 1
    return steps, tight

def counts(Ms):
    return [len(points(Ms, i)) for i in range(sum(Ms[0]) + 2)]

if sys.argv[1:] == ['--control']:
    Ms = [(9, 1, 2), (4, 4, 4), (0, 6, 6)]
    h = counts(Ms)
    h[5] += 1
    verify(Ms, h)
    raise SystemExit(0)
need(len(sys.argv) == 3, 'usage: check.py seconds seed')
try:
    limit, seed = float(sys.argv[1]), int(sys.argv[2])
except ValueError:
    need(False, 'seconds must be a number and seed an integer')
need(isfinite(limit) and limit > 0, 'seconds must be finite and positive')
need(not unimodal([1, 3, 2, 3]) and unimodal([1, 3, 3, 2]), 'the unimodality test itself')
rng = random.Random(seed)
stop, sets, steps, tight = time.time() + limit, 0, 0, None
while time.time() < stop:
    e, t = rng.randint(3, 26), rng.choice([2, 3, 4, 5, 5, 5, 5])
    if P(e) < t:
        continue
    Ms = draw(e, t)
    s, r = verify(Ms, counts(Ms))
    sets += 1
    steps += s
    if r is not None:
        tight = r if tight is None else min(tight, r)
need(sets > 0 and tight is not None, 'no set of monomials reached Lemma 4 in the given time')
print(f"seed {seed}: sample of {sets} random sets of monomials, {steps} steps, least ratio in Lemma 4 {tight:.3f}, no failure")
