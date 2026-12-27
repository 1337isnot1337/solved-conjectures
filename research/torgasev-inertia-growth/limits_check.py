"""Checks for LIMITS.md: q <= 2 s^2 (floating point) and real examples with q >= s^2+1 (exact).

For each s the examples use the largest q with T_s(1+2/(q-1)) >= 3.
Needs only the Python standard library.
"""
from fractions import Fraction as Fr
from math import comb, cos, pi

def shifted_cheb(s, x):
    # T_s(x) for rational x
    a, b = Fr(1), Fr(x)
    if s == 0: return a
    for _ in range(s-1): a, b = b, 2*x*b-a
    return b

# 1. The functional h'(1) - sum m_i h(t_i): sign pattern and total mass 2 s^2 (floating point)
for s in range(1, 13):
    t = [(1+cos(i*pi/s))/2 for i in range(s+1)]
    m = [sum(1/(1-t[j]) for j in range(1, s+1))]
    for i in range(1, s+1):
        num = 1.0; den = 1.0
        for j in range(s+1):
            if j not in (0, i): num *= 1-t[j]
            if j != i: den *= t[i]-t[j]
        m.append(num/den)
    assert all(m[i]*(-1)**i > 0 for i in range(s+1))
    assert abs(sum(map(abs, m))-2*s*s) < 1e-6*s*s and abs(sum(m)) < 1e-6*s*s
    for d in range(0, 2*s*s+3):
        lam = d-sum(a*b**d for a, b in zip(m, t))
        assert abs(lam) < 1e-6*s*s if d <= s else lam > 0
        assert lam > d-s*s-1e-6

# 2. Real examples: symmetric values, exact rationals
best = {}
for s in range(1, 13):
    q = s+1; good = None
    while True:
        top = shifted_cheb(s, 1+Fr(2, q-1))
        if top < 3: break
        good = q; q += 1
    q = good; th = 2/(shifted_cheb(s, 1+Fr(2, q-1))-1)
    L = [th*(1-shifted_cheb(s, Fr(2*j, q-1)-1))/2 for j in range(q+1)]
    f = L[:]; f[q] += 1
    assert f[q] == 0 and all(0 <= v <= 1 for v in f)
    c = [sum((-1)**(d-j)*comb(d, j)*f[j] for j in range(d+1)) for d in range(q+1)]
    assert c[q] == 1 and all(x == 0 for x in c[s+1:q])
    assert s*s+1 <= q <= 2*s*s
    best[s] = q
print('real [0,1] examples, s: q', best)
print('bound 2 s^2             ', {s: 2*s*s for s in best})
