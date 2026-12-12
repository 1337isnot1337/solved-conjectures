from collections import Counter
from math import gcd
import itertools,sys

def fields(M=500):
    comp = set()
    for p in range(2,M+1):
        if p in comp:continue
        comp.update(range(p*p,M+1,p))
        a,m=p,1
        while a<=M:
            if a>15:yield a,p,m
            m+=1;a*=p

def field(a,p,m):
    if p==2:
        add=lambda u,v:u^v
        neg=lambda u:u
    elif m==1:
        add=lambda u,v:(u+v)%p
        neg=lambda u:(-u)%p
    else:
        P=[p**i for i in range(m)]
        add=lambda u,v:sum(((u//r+v//r)%p)*r for r in P)
        neg=lambda u:sum((-u//r+(u%r!=0))%p*r for r in P)
    for c in range(1,a):
        if c%p==0:continue
        E=[];x=1
        C=[0]
        for _ in range(p-1):C.append(add(C[-1],c))
        for j in range(a-1):
            E.append(x)
            x=add((x*p)%a,C[(x*p)//a])
            if x==1:break
        if len(E)==a-1 and x==1:break
    assert len(set(E))==a-1 and x==1
    L=[-1]*a
    for i,x in enumerate(E):L[x]=i
    assert all(add(x,neg(x))==0 for x in E)
    return add,neg,E,L

def powers(a,p,m):
    add,neg,E,L=field(a,p,m)
    n=a-1
    pairs=[(L[add(x,1)],L[x]) for x in range(a)]
    for d in range(1,a):
        P=[E[(d*i)%n] for i in range(n)]+[0]
        T=set(L[add(P[j],neg(P[i]))] for j,i in pairs)
        z=(-1 in T)
        assert z==(gcd(d,n)>1) and 0 in T
        T.discard(-1)
        yield d,T,z

def bit(A):
    return sum(1<<e for e in A)
def rots(t,n):
    m=(1<<n)-1
    for i in range(n):yield ((t<<i)|(t>>(n-i)))&m

def search(a,p,m):
    n=a-1
    candidates=[]
    for d,T,z in powers(a,p,m):
        k=len(T)
        if k==1 and not z:continue
        if k>n-12:continue
        t=bit(T)
        off=[x for x,u in enumerate(rots(t,n)) if not u&t]
        if not z and (a-14)%(k-1)==0:
            r=(a-14)//(k-1)
            h=n//gcd(d-1,n)
            if 1<=r<=13 and (13-r)%h==0 and len(off)>=r-1:
                print("MATCH?",a,p,m,d,k,r,h,T,off[:21],flush=True)
        if z and k==n-13:
            for l in range(m):
                h=gcd(d-p**l,n)
                if len(set(x%h for x in T))*n//h==k:
                    print("ZERO",a,p,m,d,k,l,T,flush=True)
        if off or z or k>=a-14:
            candidates.append((d,k,z,len(off)))
    if candidates: print('C',a,len(candidates),candidates[:20],flush=True)

if __name__=='__main__':
    for args in sorted(fields(int(sys.argv[1]))):search(*args)

