"""Second-order coefficient (6) of PROOF.md, checked by series expansion."""
import sympy as sp
q, x, lam, a, b2, s, t = sp.symbols('q x lambda alpha beta sigma tau', positive=True)
p, Q = q/(1-q), q**lam
P = Q/(1-Q)
y = q + a*t + b2*t**2
V = q + a*s*t + b2*s**2*t**2
G = V**lam - (V - p*(1-x)*(1-y))**lam - P*(1-x**lam)*(1-y**lam)
e = p*(1-x)
c1 = sp.diff(G, t).subs(t, 0)
c2 = sp.diff(G, t, 2).subs(t, 0)/2
first = lam*q**(lam-1)*a*(s*(1-x**(lam-1)) - x**(lam-1)*e + P*(1-x**lam))
second = lam*q**(lam-2)*(q*b2*(s**2*(1-x**(lam-1)) - x**(lam-1)*e + P*(1-x**lam))
        + (lam-1)*a**2/2*(s**2 - x**(lam-2)*(s+e)**2 + P*(1-x**lam)))
import random
random.seed(1)
for _ in range(6):
    v = {q: sp.Rational(random.randint(1,9),10), x: sp.Rational(random.randint(1,9),10), lam: sp.Rational(random.randint(11,45),10),
         a: sp.Rational(random.randint(1,9),7), b2: sp.Rational(random.randint(1,9),5), s: sp.Rational(random.randint(1,9),11)}
    print(sp.N((c1-first).subs(v), 30, chop=True), sp.N((c2-second).subs(v), 30, chop=True))
# simple zero of k at q
k = (p*x**(lam-1)*(1-x) - P*(1-x**lam))/(1-x**(lam-1))
kp = sp.diff(k, x).subs(x, q)
claim = q**(lam-1)*(lam/(1-Q) - 1/(1-q))/(1-q**(lam-1))
for l in (sp.Rational(3,2), sp.Rational(5,2), 4):
    w = {q: sp.Rational(3,7), lam: l}
    print(sp.N(k.subs(x, q).subs(w), 20, chop=True), sp.N((kp-claim).subs(w), 25, chop=True), sp.N(claim.subs(w), 5))
