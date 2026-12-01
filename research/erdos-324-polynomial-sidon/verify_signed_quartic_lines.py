"""Verify the elimination and 2-adic coefficient bounds for signed quartic lines."""
import sympy as sp


p, q, x, y = sp.symbols("p q x y")
z = p * q
K = p**2 - p**-2 + q**2 - q**-2
A = sp.cancel(z**2 * (K * (1 + p) - 4 * (p**2 - 1/p)))
B = sp.cancel(z**2 * (K * (1 + q) - 4 * (q**2 - 1/q)))
elimination = (1 + p**4) * B**4 - (1 + q**4) * A**4
L = p**2 + q**2
first_factor = (z**2 - 1)**2 * L**2 + 4*z*(z**2 + 1)**2*L + 16*z**4

r, u = sp.symbols("r u")
second_factor = (
    8*r*(r-2)**3 + 36*r*(r-2)**2*u - 8*(r-2)*(r*r-9*r+2)*u**2
    - 24*((r-2)**2-2)*u**3 + 2*(r*r-14*r+16)*u**4
    + 3*(r-4)*u**5 + 2*u**6
)
R, U = (z + 1)**2, (z + 1) * (p + q)
cleared = sp.expand(sum(
    coefficient * R**i * U**j * z**(6-i-j)
    for (i, j), coefficient in sp.Poly(second_factor, r, u).terms()
))
assert sp.expand(
    (z+1)**2*elimination - 2*(p-q)*(z-1)*first_factor*cleared
) == 0

for (i, j), coefficient in sp.Poly(second_factor, r, u).terms():
    if (i, j) == (1, 0):
        assert coefficient == -64
        continue
    coefficient = abs(int(coefficient))
    valuation = (coefficient & -coefficient).bit_length() - 1
    slope = 2*i + j - 2
    assert slope >= 0 and 2*slope + valuation + 2*j - 6 > 0

shifted = sp.Poly(cleared.subs({p: -1+4*x, q: -1+4*y}), x, y)
assert all(coefficient % 512 == 0 for coefficient in shifted.coeffs())
assert sp.Poly(shifted.as_expr() / 512, x, y, modulus=2).as_expr() == 1

taylor = sp.Poly(cleared.subs({p: 1+x, q: 1+y}), x, y)
for (i, j), coefficient in taylor.terms():
    assert i+j >= 2
    if i+j == 3:
        assert coefficient % 64 == 0
    if 4 <= i+j <= 6:
        assert coefficient % 16 == 0
quadratic = sum(c*x**i*y**j for (i, j), c in taylor.terms() if i+j == 2)
assert sp.expand(quadratic - 64*(5*x*x - 8*x*y + 5*y*y)) == 0
print("Verified the elimination and all three odd-ratio valuation checks.")
