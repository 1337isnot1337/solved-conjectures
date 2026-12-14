#!/usr/bin/env python3
"""Rational checks for sharp.md and blocks.md. Run with python3 -I -B."""

from fractions import Fraction as Q
from math import comb, isqrt

if not __debug__:
    raise SystemExit("Run without -O to enable the checks.")


def lower_sqrt(x):
    """Round down to a multiple of 10^(-12), using integer arithmetic."""
    scale = 10**12
    n = isqrt(x.numerator * scale**2 // x.denominator)
    return Q(n, scale)


# a = sin(pi/5), c = cos(2*pi/5), d = a^2, r = sqrt(1-c^2).
# Subscripts lo, hi denote rational lower and upper bounds.
c_lo, c_hi = Q(".30901699"), Q(".30901700")
assert (4*c_lo + 1)**2 < 5 < (4*c_hi + 1)**2
d_lo, d_hi = (1-c_hi)/2, (1-c_lo)/2
a_lo, a_hi = Q(".58778524"), Q(".58778526")
assert a_lo**2 < d_lo < d_hi < a_hi**2
r_lo, r_hi = Q(".951"), Q(".952")
assert r_lo**2 < 1-c_hi**2 < 1-c_lo**2 < r_hi**2
u_lo, u_hi = (1-a_hi)/2, (1-a_lo)/2
limit = Q(".114")

# All corners for a light triple. The last corner is also the heavy endpoint.
for k, upper in enumerate(map(Q, [".035", ".213", ".3453", ".301"])):
    maximum_sum = (3-k)*limit**2 + k*u_hi
    minimum_product = limit**(3-k) * lower_sqrt(u_lo)**k
    assert maximum_sum - 2*minimum_product/a_hi < upper < d_lo
assert d_lo > Q(".34549")
print("Triangle bounds passed.")

# The successive restrictions on z_3, T and q_i.
z = Q(".013")
assert limit**2 < z
assert 1-c_hi-2*limit > Q(".462")
assert c_hi+z < Q(".323")
assert Q(".462")**2-4*z > Q(".16")
assert z/Q(".16") < Q(".082")
for h, new in [(".082", ".025"), (".025", ".018")]:
    assert (1-2*Q(h))**2 - Q(".323")**2 - 4*z > z/Q(new)
assert Q(".964")**2 - 4*z > Q(".936")**2
assert c_hi + 2*Q(".018") < Q(".346") < Q(".936")*Q(".370")
assert Q(".370")**2 / (1-Q(".370")**2) < Q(".4")**2
assert 1/(1-Q(".370")**2) < Q("1.16")

# T^2 >= (1-1.32 L^2)^2 - (0.84 L)^2 >= (1-1.7 L^2)^2.
assert 2*Q(".4")+2*limit*Q(".4")**2 < Q(".84")
assert 2*Q("1.32")+Q(".84")**2 < Q("3.4")-Q("1.7")**2*limit**2
assert 1-Q("1.7")*limit**2 > Q(".977")
assert c_hi+Q("1.32")*limit**2 < Q(".977")*Q(".335")
assert Q(".977")-Q(".335")-Q(".84")*limit*Q(".4") > Q(".603")
assert Q(".603") > Q("1.02")*a_hi
assert (Q("1.32")+Q("1.7")*c_hi)*limit < Q("1.02")-Q(".75")
print("Block bounds passed.")

# Transversal estimate.
assert r_lo**2 > Q(".904")
assert 1/r_lo < Q("1.052")
assert 2/r_lo**2-1 < Q("1.22")
assert 2*(Q("1.052")*c_hi)**2 < Q(".214")
assert Q("1.22")*limit+(Q("2.104")*c_hi+Q(".214")*limit)/Q(".904") < Q(".91")
assert Q(".91")*limit < Q(".11")
assert 1/(4*Q(".89")) < Q(".29")
assert a_lo*(1-c_hi**2) > Q(".5")
assert a_hi-r_lo/2 < Q(".113")
assert Q(".113")*Q("2.104") < Q(".25")
assert 3*(Q(".29")*Q(".91")**2+Q(".113")*Q(".214")) < 1
print("Transversal bounds passed.")

# Concavity and the eight endpoint values. For n=1, L=0 the equality
# f_1(0) = r_* is exact by definition.
assert -Q(27, 16)*(1-2*c_hi**2) + Q(27, 8)*a_hi + Q(9, 8) - 2 < 0
assert -Q(9, 8)*(1-a_hi)+Q(3, 4)-2 < 0
for L, row in [(0, ["1", None, ".960", "1.028"]),
               (limit, [".987", ".955", ".953", ".981"])]:
    b_lo, b_hi = c_lo-Q(3, 4)*L, c_hi-Q(3, 4)*L
    for n, bound in enumerate(row):
        if bound is None:
            continue
        f = lower_sqrt(1-b_hi**2)**n + a_lo*comb(n, 2)*b_lo**2 - n*L*b_hi/4 - L**2
        assert f >= Q(bound) > r_hi
print("Scalar endpoint bounds passed.")
