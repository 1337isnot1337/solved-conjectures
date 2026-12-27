"""Exact checks for the exceptional return laws in PROOF.md (rational arithmetic).

For a return law f with mean 1/m the stationary renewal set R has, for a
non-empty S = {s1 < ... < sk} in the window {0,...,L-1},
    P(R cap window = S) = m P(T > s1) f(s2-s1) ... f(sk-s(k-1)) P(T > L-1-sk).
The script builds this law from f, forms the union of independent copies, and
compares it with the window law of a renewal set with return law g.
"""
from fractions import Fraction as Fr

def first_returns(u, n):
    f = [Fr(0)] * (n + 1)
    for k in range(1, n + 1):
        f[k] = u(k) - sum(f[j] * u(k - j) for j in range(1, k))
    return f

def window_law(f, m, L):
    tail = [1 - sum(f[1:k + 1]) for k in range(L + 1)]      # P(T > k)
    law = [Fr(0)] * (1 << L)
    for S in range(1, 1 << L):
        pts = [i for i in range(L) if S >> i & 1]
        p = m * tail[pts[0]] * tail[L - 1 - pts[-1]]
        for a, b in zip(pts, pts[1:]):
            p *= f[b - a]
        law[S] = p
    law[0] = 1 - sum(law)
    return law

def avoid(law, L):
    # zeta transform: P(R cap window is a subset of X)
    z = law[:]
    for i in range(L):
        for X in range(1 << L):
            if X >> i & 1:
                z[X] += z[X ^ (1 << i)]
    return z

def unzeta(z, L):
    z = z[:]
    for i in range(L):
        for X in range(1 << L):
            if X >> i & 1:
                z[X] -= z[X ^ (1 << i)]
    return z

def union(law, n, L):
    return unzeta([x ** n for x in avoid(law, L)], L)

def is_renewal(law, L):
    # compare with the renewal set having the same one- and two-point laws
    m = sum(p for S, p in enumerate(law) if S & 1)
    u = lambda n: Fr(1) if n == 0 else sum(p for S, p in enumerate(law) if S & 1 and S >> n & 1) / m
    f = first_returns(u, L - 1) + [Fr(0)]
    return law == window_law(f, m, L)

L = 8
cases = [(Fr(1, 2), Fr(1, 10)), (Fr(1, 3), Fr(1, 20)), (Fr(4, 5), Fr(-1, 10)),
         (Fr(9, 10), Fr(-1, 20)), (Fr(9, 11), Fr(-1, 10)), (Fr(1, 2), Fr(0))]
for q, s in cases:
    u = lambda n: Fr(1) if n == 0 else 1 - q + (1 + q) * s ** n
    f = first_returns(u, 40)
    rec = [None, 1 - q + s * (1 + q)]
    rec.append(q * (1 - s) * rec[1] - 2 * s)
    while len(rec) < 41:
        rec.append(q * (1 - s) * rec[-1] + s * rec[-2])
    assert f[1:] == rec[1:] and min(f[1:]) >= 0
    law = window_law(f, 1 - q, L)
    assert min(law) >= 0 and sum(law) == 1 and is_renewal(law, L)
    two, three = union(law, 2, L), union(law, 3, L)
    u2 = lambda n: Fr(1) if n == 0 else 1 - q**2 + 2 * q**2 * s**n + (1 - q**2) * s**(2 * n)
    g = first_returns(u2, 40)
    assert min(g[1:]) >= 0 and two == window_law(g, 1 - q**2, L)
    print(f"q={q} s={s}: f(1),f(2),f(3)={f[1]},{f[2]},{f[3]}; union of 2 renewal: True;"
          f" union of 3 renewal: {is_renewal(three, L)}; union of 4 renewal: {is_renewal(union(law, 4, L), L)}")
# control: a law outside the family
h = [Fr(0), Fr(1, 2), Fr(1, 4), Fr(1, 4)] + [Fr(0)] * 40
law = window_law(h, Fr(4, 7), L)
print("control f=(1/2,1/4,1/4): renewal", is_renewal(law, L), "; union of 2 renewal:", is_renewal(union(law, 2, L), L))

# the parameter region (3): f >= 0 exactly when the criterion holds
def allowed(q, s):
    if s >= 0:
        return 2 * s <= q * (1 - s) * (1 - q + s * (1 + q))
    c = -s
    return 4 * c <= q**2 * (1 + c)**2 and c * (1 + q) <= 1 - q
bad = good = 0
for i in range(1, 30):
    for j in range(-29, 30):
        q, s = Fr(i, 30), Fr(j, 30)
        a, b = 1 - q + s * (1 + q), None
        b = q * (1 - s) * a - 2 * s
        ok = a >= 0 and b >= 0
        a, b = float(a), float(b)
        fq, fs = float(q), float(s)
        for _ in range(400):
            if not ok:
                break
            a, b = b, fq * (1 - fs) * b + fs * a
            r = max(abs(a), abs(b))
            if r:
                a, b = a / r, b / r
            ok = b >= -1e-12
        assert ok == allowed(q, s), (q, s)
        good += ok; bad += not ok
print("parameter region: grid agrees,", good, "allowed,", bad, "excluded")
