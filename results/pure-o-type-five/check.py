"""Exact checks for the type-five argument. Usage: check.py seconds seed.

Random monomials of one degree e in three variables. For every degree i the
script recomputes, from the point sets themselves,
  * h_{i+1}-h_i = Z-T,  the defect identity 5P(m)-h_i = sum |E_j|,
  * T = sum (m+1-loss_j),  Z <= sum w_j,
  * 2|E_j| >= S_j^2/(j+2) whenever 2m < i,
and that the Hilbert function is unimodal for at most five monomials.
"""
import random, sys, time
limit, seed = float(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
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

stop, algebras, steps, tight = time.time() + limit, 0, 0, None
while time.time() < stop:
    e, t = rng.randint(3, 26), rng.choice([2, 3, 4, 5, 5, 5, 5])
    if P(e) < t:
        continue
    Ms = draw(e, t)
    U = [points(Ms, i) for i in range(e + 2)]
    h = [len(u) for u in U]
    assert h[e] == t and h[e + 1] == 0
    fell = False
    for i in range(1, e + 1):
        assert not (fell and h[i] > h[i - 1]), (Ms, h)
        fell |= h[i] < h[i - 1]
    algebras += 1
    for i in range(e):
        m = e - i
        for perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            Ns = sorted((tuple(M[v] for v in perm) for M in Ms), key=lambda M: -M[2])
            Ui, Un = points(Ns, i), points(Ns, i + 1)
            Z = sum(u[2] == 0 for u in Un)
            T = sum((u[0], u[1], u[2] + 1) not in Un for u in Ui)
            assert h[i + 1] - h[i] == Z - T
            seen, total, losses, ws = set(), 0, 0, 0
            for j, M in enumerate(Ns, 1):
                D = triangle(M, i)
                assert len(D) == P(m)
                E = {u for u in D if min(u) < 0 or u in seen}
                seen |= D
                top = {u for u in D if u[2] == M[2]}
                assert len(top) == m + 1
                loss = len(top & E)
                w = sum(u[2] == -1 and u[0] >= 0 and u[1] >= 0 for u in D)
                total += len(E); losses += loss; ws += w
                if 2 * m < i:
                    S = loss + w
                    assert 2 * len(E) * (j + 2) >= S * S, (Ns, i, j)
                    if S:
                        r = 2 * len(E) * (j + 2) / (S * S)
                        tight = r if tight is None else min(tight, r)
            assert total == t * P(m) - h[i]
            assert T == t * (m + 1) - losses
            assert Z <= ws
            steps += 1
print(f"seed {seed}: {algebras} algebras, {steps} checked steps, least ratio {tight:.3f}")
