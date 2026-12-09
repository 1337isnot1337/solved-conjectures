# Inverting the divisor search for a three-prime finish

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). The [near-miss prefix](four-prime-near-miss-port-factorization.md) ends at (V,h)=(437643206742,1889). This note gives an alternative exact parametrization and excludes a bounded terminal-defect range, not every three-prime finish.

Write the three prospective primes in increasing order a<b<s and set j=ha−V, U=Va, c=jb−U. The port equations imply j,c>0 and

    j | V²+h c,   j≡−V (mod h),   c | V²a²+j,   a=(V+j)/h.

For the first divisibility multiply jb=Va+c by h and reduce modulo j. Conversely, for fixed c and such a divisor j, if a is coprime to V, then gcd(h,j)=1 and gcd(U,j)=1, so b=(U+c)/j is an integer, gcd(c,j)=1, and c | U²+j makes s=(Ub+1)/c integral. The search therefore factors the linear expression V²+h c in the chosen terminal defect c, instead of a different quadratic norm at each possible first prime. Sorting bounds j≤2V: if ha≥3V+1, then h/V−3/a≥1/(Va), already larger than the final 1/(Vabs). Also gcd(c,V)=1 in any genuine prime filling since c≡hab (mod V).

## Reciprocity at this port

As a,b,s are odd, so are j,c. The congruences c≡−U≡−h a² mod j and U²≡−j mod c give Jacobi symbols (−hc/j)=(−j/c)=1, with units because the primes are coprime to V. Multiplying and applying reciprocity to c and j gives

    (h/j) = (−1)^(e(j)+e(c)+e(j)e(c)),    e(x)=(x−1)/2 mod 2.

Here h≡1 mod 4, so (h/j)=(j/h)=(−V/h)=1. Consequently j≡c≡1 mod 4. Since V≡2 mod 4 and h≡1, the formulas force a,b,s≡3 mod 4. The symbol can be checked by trial division of 1889 and exponentiating −V≡1573 to 944 modulo 1889.

## Exact scan for c≤4001

Among c≡1 mod 4 with gcd(c,V)=1 there are 561 choices through 4001. Full factorizations of V²+h c give 8520 divisor checks. Only j=84689 for c=1 passes j≤2V and j≡−V mod h. It also passes the second divisibility and ordering, but gives a=231679879=179·1294301. Hence **no three-prime finish has terminal defect ≤4001** at this port.

The tested factor search used trial division, strong prime tests as hints, and Brent's factor search. Every accepted prime factor larger than 997 had a recursive full-factorization Pocklington certificate; 3225 such factorizations were certified including recursive dependencies. The exact counts can also be reproduced with the following factor finder and independent certificates. The factor finder merely proposes factors.

~~~python
from functools import cache
from math import gcd, isqrt, prod
from sympy import factorint

@cache
def factors(n):
    fs=tuple((int(q),int(e)) for q,e in factorint(n).items())
    assert prod(q**e for q,e in fs)==n
    for q,_ in fs:
        prove(q)
    return fs

@cache
def prove(q):
    if q<=997:
        assert q>=2 and all(q%d for d in range(2,isqrt(q)+1))
        return
    for r,_ in factors(q-1):
        assert any(pow(a,q-1,q)==1 and
                   gcd(pow(a,(q-1)//r,q)-1,q)==1
                   for a in range(2,100))

V,h=437643206742,1889
prove(h)
assert pow((-V)%h,(h-1)//2,h)==1
counts=[0,0,0]
hits=[]
for c in range(1,4002,4):
    if gcd(c,V)!=1:
        continue
    counts[0]+=1
    divisors=[1]
    for p,e in factors(V*V+h*c):
        divisors=[j*p**i for j in divisors for i in range(e+1)]
    counts[1]+=len(divisors)
    for j in divisors:
        if j>2*V or (V+j)%h:
            continue
        counts[2]+=1
        a=(V+j)//h
        U=V*a
        if gcd(a,V)!=1 or (U*U+j)%c:
            continue
        b,rem=divmod(U+c,j)
        assert not rem
        s,rem=divmod(U*b+1,c)
        assert not rem
        if a<b<s:
            hits.append((c,j,a,b,s))
assert counts==[561,8520,1]
assert hits==[(1,84689,231679879,1197240789041771,
               121391985197695797223675423552530079)]
assert 179*1294301==hits[0][2]
~~~
