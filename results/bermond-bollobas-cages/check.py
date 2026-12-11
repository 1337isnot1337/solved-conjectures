"""Supplementary finite tests of the progression and the two margins."""
from fractions import Fraction as F
from math import pi, sin, isqrt

p = 257
assert all(p % r for r in range(2, isqrt(p)+1))
lower = p*(1-F(1, 2**(p-1))) - F(120*(p-1), p*p)
assert lower > F(513, 2)
assert F(513, 2)*(F(1, 2)-F(1, 2048)) > 128
for z in (2, 3, 5, 8, 19):
    def density(t):
        return 2*z*(z+1)*sin(t)**2/((z-1)**2+4*z*sin(t)**2)
    actual = sum(density(j*pi/p) for j in range(1, p))
    assert abs(actual-p*(1-(z-1)/(z**p-1))) < 1e-10
    for i in (1, 7, 64, 128, 256):
        t = i*pi/p
        mass = 2*sin(t)*sum(sin((2*r+1)*t)*z**(-r) for r in range(128))
        assert abs(mass-density(t)) < 1e-12
        for k in (1, 7, 64, 128, 256):
            u = k*pi/p
            dot = sum(sin(j*t)*sin(j*u) for j in range(1, p))
            assert abs(2*sin(t)*dot/(p*sin(u))-(i == k)) < 1e-10
print("Exact prime and exponent margins passed. Sampled mass and sine identities passed.")
