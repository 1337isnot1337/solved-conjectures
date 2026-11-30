"""Exact checks for the missing-label quotient and binomial minors."""
from fractions import Fraction as F
from math import comb
from random import Random


def mul(a,b,n):
    out = [0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b[:n-i]):
            out[i+j] += x*y
    return out


def product(xs,n):
    p = [1]+[0]*(n-1)
    for x in xs:
        p = mul(p,[1,x],n)
    return p


def det(xs):
    a = [[F(x) for x in row] for row in xs]
    d = F(1)
    for i in range(len(a)):
        j = next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return 0
        if j != i:
            a[i],a[j] = a[j],a[i]
            d = -d
        p = a[i][i]
        d *= p
        for row in a[i+1:]:
            q = row[i]/p
            for k in range(i,len(row)):
                row[k] -= q*a[i][k]
    return d


rng = Random(657)
for _ in range(800):
    m = rng.randrange(10,28)
    K,B = rng.randrange(5),rng.randrange(6)
    row = set(rng.sample(range(1,500),m))
    b = rng.randrange(B+1)
    exc = set(rng.sample(sorted(row),b))
    missing = set(rng.sample(sorted(set(range(1,500))-row),rng.randrange(K+b+1)))
    L = (row-exc)|missing
    h = K+B+1
    n = h+2*B+1
    num,den = product(L,n),product(row,n)
    c = []
    for j,x in enumerate(num):
        c.append(x-sum(den[i]*c[j-i] for i in range(1,j+1)))
    assert mul(c,product(exc,n),n) == product(missing,n)
    assert det([[c[h+i+j] for j in range(B+1)] for i in range(B+1)]) == 0
    assert det([[comb(m+h+i+j-1,h+i+j)
                 for j in range(B+1)] for i in range(B+1)]) != 0
print("800 exact quotient recurrences and binomial minors passed")
