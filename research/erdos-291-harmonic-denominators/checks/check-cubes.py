from fractions import Fraction
from math import lcm
from math import isqrt

def primerange(start, stop):
    return (p for p in range(start, stop) if all(p % t for t in range(2, isqrt(p) + 1)))
limit=1000
h=[Fraction(0)]
shortfalls=[1]
L=1
for n in range(1,limit+1):
    h.append(h[-1]+Fraction(1,n))
    L=lcm(n,L)
    shortfalls.append(L//h[-1].denominator)
checks=0
cubes=0
for p in primerange(3,limit+1):
    for n in range(1,limit+1):
        power=p
        while power<=n:
            k=n//power
            assert ((h[n].denominator%power)!=0)==(h[k].numerator%p==0),(p,n,power)
            checks+=1
            power*=p
        top=power//p
        rule=top>=p**3 and h[n//(top//(p*p))].numerator%p==0
        assert (shortfalls[n]%p**3==0)==rule,(p,n)
        cubes+=rule
    for k in range(limit//p):
        if h[k].numerator%p: continue
        c=h[k]/p
        for r in range(p):
            z=h[r]+c
            assert (h[k*p+r].numerator%p==0)==(z.numerator%p==0)
print('Prime-power denominator tests:',checks,'through',limit,'; observed cube obstructions:',cubes)
