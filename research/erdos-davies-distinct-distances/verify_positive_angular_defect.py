"""Check the folded polynomial identity and a uniform bound on its derivative."""

from fractions import Fraction as F

for n in range(-1000, 1001):
    x = F(n, 1000)
    assert (1+x)*(2*x-1)**2 == 1 + 4*x**3 - 3*x
    # Derivative of sin(phi)*(2*cos(phi)-1)^2 expressed in x=cos(phi).
    deriv = x*(2*x-1)**2 - 4*(1-x*x)*(2*x-1)
    assert abs(deriv) <= 21
print("Verified 2001 rational folded-angle polynomial cases.")
