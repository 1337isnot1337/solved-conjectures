"""Exact check of the CSS-star expectation bound and control affine transversals."""
from fractions import Fraction
from math import comb
from itertools import product

b=11;rho=Fraction(1,15)
def exact_on_support(s,k):
    return sum((-1)**j*comb(s,j)*(16**max(0,k-(b-s+j))-1) for j in range(s+1))
upper=sum(comb(b,t)*rho**t*(1-rho)**(b-t)*(16**max(0,t-5)-1)
          for t in range(b+1))
for s in range(7,b+1):
    term=0
    for t in range(s,b+1):
        r=s-1 if 2*(t-4)>s else 0
        term+=comb(b-s,t-s)*rho**t*(1-rho)**(b-t)*min(2**(25-s),2**(4*(t-5)-r))
    upper+=comb(b,s)*exact_on_support(s,5)*term
assert upper<Fraction(1,20)
print('Exact expectation upper bound:',upper,float(upper))

def table(p,add,mul):
    return [[(x if d==p else add(y,mul(d,x))) for x in range(p) for y in range(p)]
             for d in range(p+1)]

def gf4mul(a,b):
    x=0
    while b:
        if b&1:x^=a
        a<<=1
        if a&4:a^=7
        b>>=1
    return x

for p,P,add,mul in [(3,3,lambda x,y:(x+y)%3,lambda x,y:x*y%3),
                     (4,2,lambda x,y:x^y,gf4mul),
                     (5,5,lambda x,y:(x+y)%5,lambda x,y:x*y%5)]:
    L=table(p,add,mul)
    counts={'stars':0,'dual hyperovals':0}
    for choice in product(range(p),repeat=p+1):
        t=[sum(L[d][x]==choice[d] for d in range(p+1)) for x in range(p*p)]
        if len({u%P for u in t})>1:continue
        if max(t)==p+1:counts['stars']+=1
        else:
            assert P==2 and set(t)<={0,2}
            counts['dual hyperovals']+=1
    assert counts['stars']==p*p
    print('AG order',p,'transversals',p**(p+1),counts)
