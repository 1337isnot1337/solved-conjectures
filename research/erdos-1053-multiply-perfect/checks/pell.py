from collections import Counter
from math import isqrt
from subprocess import check_output

def pell(a):
    z = isqrt(a)
    assert z*z < a
    j, q, term = 0, 1, z
    h0, h, k0, k = 0, 1, 1, 0
    while True:
        h0, h, k0, k = h, term*h+h0, k, term*k+k0
        if h*h-a*k*k == 1:
            return h, k
        j = q*term-j
        q = (a-j*j)//q
        term = (z+j)//q

def primes(n):
    return [p for p in range(2, n+1) if all(p%j for j in range(2,isqrt(p)+1))]

def T(t,x):
    a,b=1,x
    for _ in range(t):
        a,b=b,2*x*b-a
    return a

def F(t,x):
    a,b=1,2*x-1
    for _ in range(t//2):
        a,b=b,2*x*b-a
    return a

cases=[(p,m) for p in primes(97) for m in range(2,26) if p**m < 10**27]
rows=[(p**m-1)//(p-1) for p,m in cases]
lines=check_output(['factor', *map(str, rows)],text=True).splitlines()
hist = Counter()
for (p,m),row,line in zip(cases,rows,lines,strict=True):
    c=Counter(map(int,line.split(':')[1].split()))
    D=1
    for q,b in c.items():
        if b%2:
            D*=q
    assert isqrt(row//D)**2*D==row
    a=D*(p-1)*(p if m%2 else 1)
    target=2*p**m-1 if m%2 else p**(m//2)
    x1,_=pell(a)
    x,y=1,x1
    t=0
    while x<target:
        x,y=y,2*x1*y-x
        t+=1
    assert x==target
    if m%2:
        assert t==1 or (p,t)==(3,3)
    elif p==2:
        assert t==1
    else:
        assert t&(t-1)==0
        assert (p-1)%(4*t)==0 or (p+1)%(4*t)==0
    hist[m%2,t]+=1
identities=0
for x in range(-15,32):
    for t in range(1,50,2):
        assert T(t,x)+1==(x+1)*F(t,x)**2
        identities+=1
print(len(rows), 'prime-power rows; (length parity,index):', sorted(hist.items()))
print(identities, 'Chebyshev identities')
