"""Finite checks for the two totally real generator notes. Python standard library."""
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations_with_replacement, product
from math import prod, isqrt


def lower_log(x, n=26):
    """Lower and upper bound from 2 atanh((x-1)/(x+1)), for rational x > 1."""
    y = (x-1)/(x+1)
    assert F(0) < y < F(1)
    lo = 2*sum(y**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*y**(2*n+1)/((2*n+1)*(1-y*y))


def constants():
    p, q = F(161803398, 10**8), F(161803399, 10**8)
    assert p*p-p < 1 < q*q-q
    a_low, a_high = lower_log(p)[0], lower_log(q)[1]
    b_low, b_high = F(89945, 100000), F(89946, 100000)
    assert b_low*b_low < p/2 < q/2 < b_high*b_high
    t_low, t_high = lower_log(F(2))
    r_low = lower_log(1+F(1414213, 10**6))[0]
    assert F(1414213, 10**6)**2 < 2
    assert F(46, 100) < a_low and 2*t_high < 3*a_low
    assert F(1, 2)+(1-t_low)/(2*r_low) < F(675, 1000)
    assert F(1, 2)+(1-t_low)/(4*r_low) < F(588, 1000)
    assert F(642, 1000) < (1-p**-2)/(2*a_high)
    assert (1-q**-2)/(2*a_low) < F(643, 1000)
    assert F(793, 1000) < (1-1/p)/a_high
    assert (1-1/q)/a_low < F(794, 1000)
    assert F(713, 1000) < b_low*(1-1/p)/a_high
    assert b_high*(1-1/q)/a_low < F(715, 1000)
    # A lower Taylor polynomial for exp(1-eta).
    t = F(999, 1000)
    assert 2*F(229, 1000)*(1+t+t**2/2+t**3/6) > F(6, 5)
    print("rational constant enclosures passed")


def square(norms, z):
    size = 1 << len(norms)
    norm = [prod(q for i,q in enumerate(norms) if m >> i & 1) for m in range(size)]
    g = [prod(q-1 for i,q in enumerate(norms) if m >> i & 1) for m in range(size)]
    def mu(m):
        return (-1)**m.bit_count()
    divisors = [m for m in range(size) if norm[m] <= z]
    G = sum(F(1,g[m]) for m in divisors)
    y = {m:F(mu(m), g[m])/G for m in divisors}
    lam = {e:norm[e]*sum(mu(h^e)*y[h] for h in divisors if h&e==e)
           for e in divisors}
    assert lam[0]==1 and all(abs(lam[e])<=norm[e] for e in divisors)
    for h in divisors:
        assert sum(lam[e]/norm[e] for e in divisors if h&e==h)==y[h]
    assert sum(lam[e]*lam[f]/norm[e|f] for e,f in product(divisors, repeat=2)) == 1/G
    # Sum over all nonnegative exponent vectors of norm <= z.
    def mass(k, bound):
        if k==0:
            return F(1)
        acc, w = F(0), 1
        while w<=bound:
            acc += mass(k-1, bound//w)/w
            w *= norms[k-1]
        return acc
    assert mass(len(norms), z)<=G


# a + b*phi is stored as (a,b). No floating point in order or membership tests.
ONE, PHI, DELTA = (1,0), (0,1), (-1,1)


def mul(x,y):
    (a,b),(c,d)=x,y
    return (a*c+b*d, a*d+b*c+b*d)


def sub(x,y):
    return (x[0]-y[0],x[1]-y[1])


def conj(x):
    a,b=x
    return (a+b,-b)


def sign(z):
    a,b=z
    u=2*a+b
    if u*b>=0:
        return int(u+b>0)-int(u+b<0)
    return (1 if u*u>5*b*b else -1)*(1 if u>0 else -1)


def compare(x,y):
    return sign(sub(x,y))


def is_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def norm(x):
    a,b=x
    return abs(a*a+a*b-b*b)


def prime_element(x):
    n = norm(x)
    if is_prime(n):
        return True
    p = isqrt(n)
    return p*p==n and is_prime(p) and p%5 in (2,3) and x[0]%p==x[1]%p==0


def omitted(x):
    # Inert 2,3 and all prime ideals above 5,11,19,29,31,41.
    return any(norm(x)%p==0 for p in (2,3,5,11,19,29,31,41))


def strip(limit):
    result = []
    for c in range(limit+1):  # c = (x-x')/sqrt(5), if x > 1 and |x'| <= 1
        # x' = a - c*(sqrt(5)-1)/2. Test nearby integers, using sqrt by floor.
        a0=(isqrt(5*c*c)-c)//2
        for a in range(a0-1,a0+3):
            x=(a,c)
            if compare(x,ONE)<=0 or compare(x,(limit,0))>0:
                continue
            r=conj(x)
            # 1/(2*phi) < r^2 <= phi/2
            twice=mul((2,0),mul(r,r))
            if compare(twice,DELTA)>0 and compare(twice,PHI)<=0 and prime_element(x):
                result.append(x)
    return sorted(result,key=cmp_to_key(compare))


def test_signed():
    data=strip(3000)
    retained=[x for x in data if not omitted(x)
              and omitted(sub(x,DELTA)) and omitted(sub(x,(1,-1)))]
    assert len(retained)>16
    assert {sign(conj(x)) for x in retained}=={-1,1}
    hazards = 0
    for i,x in enumerate(data):
        for y in data[:i]:
            if compare(sub(x,y),ONE)<0:
                assert sub(x,y)==DELTA
                hazards+=1
    assert hazards>0
    arr=[ONE]
    for k in range(1,5):
        for factors in combinations_with_replacement(retained[:16],k):
            y=ONE
            for x in factors:
                y=mul(y,x)
            arr.append(y)
    arr.sort(key=cmp_to_key(compare))
    assert all(compare(sub(y,x),ONE)>=0 for x,y in zip(arr,arr[1:]))
    print("strip primes",len(data),"unit gaps",hazards,"retained",len(retained),
          "separated products",len(arr))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable assertions.")
    constants()
    for ns in [(2,2,3,5,7,7,11),(4,5,9,11,11,19,19),(2,3,4,8,9,25,49)]:
        for z in (1,2,3,5,10,16,30,70,120,200):
            square(ns,z)
    print("30 ideal sieve tests passed")
    test_signed()
