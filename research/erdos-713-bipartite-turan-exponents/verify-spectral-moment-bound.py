"""Verify the univariate rational inequalities in the paired moment bound."""

from fractions import Fraction as Q
from math import comb


class Polynomial:
    def __init__(self, *coefficients):
        self.coefficients = tuple(map(Q, coefficients))

    def __add__(self, other):
        if not isinstance(other, Polynomial):
            other = Polynomial(other)
        n = max(len(self.coefficients), len(other.coefficients))
        coefficients = [Q(0)] * n
        for i, value in enumerate(self.coefficients):
            coefficients[i] += value
        for i, value in enumerate(other.coefficients):
            coefficients[i] += value
        return Polynomial(*coefficients)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial(*(-value for value in self.coefficients))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Polynomial):
            other = Polynomial(other)
        n = len(self.coefficients) + len(other.coefficients) - 1
        coefficients = [Q(0)] * n
        for i, left in enumerate(self.coefficients):
            for j, right in enumerate(other.coefficients):
                coefficients[i+j] += left * right
        return Polynomial(*coefficients)

    __rmul__ = __mul__

    def square(self):
        return self * self


def bernstein(poly, lo, hi):
    """Return coefficients in the Bernstein basis on the closed interval."""
    coefficients = poly.coefficients
    degree = len(coefficients) - 1
    local = [
        (hi-lo)**j * sum(
            coefficients[i] * comb(i, j) * lo**(i-j)
            for i in range(j, degree+1)
        )
        for j in range(degree+1)
    ]
    return [
        sum(local[j] * Q(comb(i, j), comb(degree, j)) for j in range(i+1))
        for i in range(degree+1)
    ]


def positive(poly, lo, hi):
    pending = [(lo, hi, 0)]
    leaves = 0
    while pending:
        a, b, depth = pending.pop()
        if min(bernstein(poly, a, b)) > 0:
            leaves += 1
            continue
        if depth == 40:
            raise ArithmeticError(f"uncertified sign on [{a}, {b}]")
        mid = (a+b) / 2
        pending.extend(((a, mid, depth+1), (mid, b, depth+1)))
    return leaves


T = Q(2621569, 5000000)
U = Q(262157, 500000)
r = Polynomial(0, 1)
p = 1-r
old = Q(3, 4)-Q(9, 20)*r
new = Q(1457, 2000)-Q(423, 1000)*r
left = Q(123, 200)
right = Q(309, 500)


def auxiliary(k):
    g = 2-k
    z = 1-k*g
    p_t = p*k.square() + r*((k*g).square()+z.square())
    q = p.square()+2*k*p*r+2*(k*r).square()
    return g, z, p_t, q


def bound_check(k, target, lo, hi):
    _, _, p_t, q = auxiliary(k)
    return positive(4*target**2*k.square()-p_t*q, lo, hi)


print("Outer Cauchy bound:", bound_check(old,T,Q(0),Q(3,5)),
      bound_check(old,T,Q(63,100),Q(1)))
print("Central Cauchy bound:", bound_check(new,U,Q(3,5),Q(63,100)))
print("Restricted Cauchy bound:", bound_check(new,T,Q(3,5),left),
      bound_check(new,T,right,Q(63,100)))

g, z, p_t, _ = auxiliary(new)
y = 2*new*g-1
v = p-r*y
surplus = (4*T**2*r*y*new*(new.square()*v+p*z)
           -(p*r+Q(7,10000))*p*p_t.square())
print("Ideal mixed surplus:", positive(surplus,left,right))

a = p*r*y*new
b = r*((p-2*r*y)*new.square()+p*z)
c = p*r*y-b
gradient = Q(9,16)*p*r*(p*p_t).square()-4*U**2*(r*a.square()+p*(b.square()+c.square()))
print("Ideal mixed gradient:", positive(gradient,left,right))

budget = Q(13,20000)**2
assert 2*(U**2-T**2) < budget
assert Q(13,20000)+7*budget < Q(7,10000)
assert Q(9,16)+Q(1,16)*(1+Q(50,23)**2) < 1
