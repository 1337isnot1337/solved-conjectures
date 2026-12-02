from math import isqrt
from collections import Counter
from subprocess import check_output
primes=[p for p in range(2,100) if all(p%d for d in range(2,isqrt(p)+1))]
cases=[(p,m) for p in primes for m in range(2,90) if p**m<10**32]
vals=[(p**m-1)//(p-1) for p,m in cases]
lines=check_output(['factor', *map(str,vals)], text=True).splitlines()
counts=Counter()
for (p,m),line in zip(cases,lines,strict=True):
    factors=Counter(map(int,line.split(':')[1].split()))
    for q,b in factors.items():
        if q==2 or (q+1)%p: continue
        t=q+1;c=0
        while t%p==0:
            t//=p
            c+=1
        if p==2 and t==1:
            assert c==1 or m%c==0
            counts['Mersenne']+=1
        else:
            assert (b+2)*c<m,(p,m,q,b,c)
            counts['single minus']+=1
    if p==2:continue
    for c in range(1,m):
        u=p**c
        plus=sum(b for q,b in factors.items() if q%2 and q%u==1)
        minus=sum(b for q,b in factors.items() if q%2 and (q+1)%u==0)
        if plus+minus:
            assert (plus+minus+2)*c<=m
            counts['both signs']+=1
        if minus:
            assert (minus+2)*c<m
            counts['all minus']+=1
print(len(cases),'rows',dict(counts))
