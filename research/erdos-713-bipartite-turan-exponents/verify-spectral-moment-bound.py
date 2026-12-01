"""Verify the univariate rational inequalities in the paired moment bound."""

from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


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
require(2*(U**2-T**2) < budget, "Cauchy error budget too small")
require(Q(13,20000)+7*budget < Q(7,10000), "insufficient mixed surplus")
require(Q(9,16)+Q(1,16)*(1+Q(50,23)**2) < 1, "covariance multiplier too large")


# Rigorous bounds for the mean-profile theorem.
mean_target = Q(524311, 1000000)
mean_left, mean_right = Q(61, 100), Q(5, 8)
require(Q(1, 5) + Q(27, 50) - Q(5, 18) - Q(2, 5) > 0,
        "mean quadratic form is not positive")
require(Q(9, 25) > Q(1, 4), "singleton quadratic form is not positive")
require(Q(9, 10)**2 > Q(5, 12), "insufficient paired deficit multiplier")
bounds=[
    bound_check(old,mean_target,Q(0),Q(3,5)),
    bound_check(new,mean_target,Q(3,5),mean_left),
    bound_check(new,mean_target,mean_right,Q(16,25)),
    bound_check(old,mean_target,Q(16,25),Q(1)),
]
print("Localization:",bounds)

S=2**44


class Interval:
    def __init__(self, lo, hi=None):
        self.lo=lo
        self.hi=lo if hi is None else hi

    @staticmethod
    def rat(x):
        value=Q(x)*S
        return Interval(value.__floor__(),value.__ceil__())

    def __add__(self, other):
        return Interval(self.lo+other.lo,self.hi+other.hi)

    def __sub__(self, other):
        return Interval(self.lo-other.hi,self.hi-other.lo)

    def __mul__(self, other):
        products=[self.lo*other.lo,self.lo*other.hi,self.hi*other.lo,self.hi*other.hi]
        return Interval(min(products)//S,-(-max(products)//S))

    def __truediv__(self, other):
        if other.lo<=0:
            raise ArithmeticError("denominator includes zero")
        return self*Interval(S*S//other.hi,-(-S*S//other.lo))

    def sqrt(self):
        if self.lo<0:
            raise ArithmeticError("argument includes negative values")
        lo=isqrt(self.lo*S)
        hi=isqrt(self.hi*S)
        return Interval(lo,hi+(hi*hi<self.hi*S))

    def __repr__(self):
        return f"[{self.lo/S},{self.hi/S}]"


one=Interval.rat(1)
two=Interval.rat(2)
rho_floor=Interval.rat(Q(936,1000))
rho_ceil=Interval.rat(Q(95,100))
full_r=Interval(Interval.rat(mean_left).lo,Interval.rat(mean_right).hi)
all_rho=Interval(rho_floor.lo,rho_ceil.hi)


def terms(r,rho):
    z=(one-r)/r
    return z,(z*(one-rho)).sqrt(),(one-z*rho/two).sqrt()


def h(r,rho):
    _,a,b=terms(r,rho)
    return rho.sqrt()*(a+b)-one


z,a,b=terms(full_r,all_rho)
# h decreases in rho and in z, hence increases in r.
require(((one-all_rho)/(two*a)-all_rho/(Interval.rat(4)*b)).hi < 0,
        "bracket equation is not decreasing in z")
require(((a+b)/(two*all_rho.sqrt())
         -all_rho.sqrt()*(z/(two*a)+z/(Interval.rat(4)*b))).hi < 0,
        "bracket equation is not decreasing in rho")
require(h(Interval.rat(mean_left),Interval(rho_floor.lo)).lo > 0, "lower root sign")
require(h(Interval.rat(mean_right),Interval(rho_ceil.hi)).hi < 0, "upper root sign")


@cache
def root(r):
    r=Interval.rat(r)
    lo,hi=rho_floor.lo,rho_ceil.hi
    while hi-lo>128:
        mid=(lo+hi)//2
        sign=h(r,Interval(mid))
        if sign.lo>0:
            lo=mid
        elif sign.hi<0:
            hi=mid
        else:
            # At a rounding-indeterminate midpoint, certify a narrow bracket.
            lo=max(lo,mid-64)
            hi=min(hi,mid+64)
            if not(h(r,Interval(lo)).lo>0 and h(r,Interval(hi)).hi<0):
                raise ArithmeticError("root bracket inconclusive")
    return Interval(lo,hi)


def verify(lo,hi):
    r=Interval(Interval.rat(lo).lo,Interval.rat(hi).hi)
    p=one-r
    rho=Interval(root(lo).lo,root(hi).hi)
    w=(r*rho).sqrt()
    v=(p*(one-rho)).sqrt()
    u=(r-p*rho/two).sqrt()
    y=p*w/r
    e=(p*v+two*p*w+r*u)/two
    if e.hi>=Interval.rat(mean_target).lo:
        return False
    # Reverse the quotient when evaluating gamma to keep its denominator positive.
    try:
        g=(w/(two*u)+y/v-two)/(w*y/(two*u)+w*y/v-v-u)
    except ArithmeticError:
        return False
    A=(one-g*w)/(two*v)
    B=(one-g*y)/(two*u)
    return (g.lo>0 and g.hi<=one.hi
            and A.lo>=Interval.rat(Q(9,10)).hi
            and B.lo>=Interval.rat(Q(2,5)).hi)


pending = [(mean_left, mean_right, 0)]
count=0
while pending:
    lo,hi,depth=pending.pop()
    if verify(lo,hi):
        count+=1
        continue
    if depth>=28:
        raise ArithmeticError(f"not certified on [{lo}, {hi}]")
    mid=(lo+hi)/2
    pending.extend(((lo,mid,depth+1),(mid,hi,depth+1)))
print("Mean-profile bound and multipliers:",count,"certified intervals")
