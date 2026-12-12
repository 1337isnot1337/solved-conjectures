from itertools import product
from fractions import Fraction
def encode(g,x,p=-1):
    return '('+''.join(sorted(encode(g,y,x) for y in g[x] if y!=p))+')'
def extend(prev):
    seen={}
    for t in prev:
        for w in range(len(t)):
            g=t+[[]];g[w]=g[w]+[len(t)];g[-1]=[w]
            seen[min(encode(g,x) for x in range(len(g)))]=g
    return list(seen.values())
def cp(g,x,p=-1):
    # coefficient index d counts d edges of a matching, with sign
    h=[1]; c=[0]
    for y in g[x]:
        if y==p:continue
        a,b=cp(g,y,x)
        old=h
        h=[0]*(len(old)+len(a)-1);d=[0]*len(h)
        for j,u in enumerate(a):
            for i,v in enumerate(old):
                h[i+j]+=u*v;d[i+j]+=u*c[i]
        for i,u in enumerate(old):
            for j,v in enumerate(b):
                d[i+j]-=u*v
        c=d
    return [h[i]+(c[i-1] if i else 0) for i in range(len(h))]+[c[-1]],h
def distinct(g):
    co=cp(g,0)[0];n=len(g)
    a=[Fraction(0 if i&1 else co[i//2]) for i in range(n+1)][::-1]
    b=[(i+1)*v for i,v in enumerate(a[1:])]
    while b:
        while len(a)>=len(b):
            r=a[-1]/b[-1]
            for j,v in enumerate(b):a[j+len(a)-len(b)]-=r*v
            while a and a[-1]==0:a.pop()
        a,b=b,a
    return n+1-len(a)
def criterion(g,s,d):
    p=1000003;B={}
    for t in range(d):
        v=s.copy()
        s=[sum(v[x] for x in neigh) for neigh in g]
        for i,u in enumerate(v):
            if not u: continue
            if i in B:
                v[:]=[(a-u*b)%p for a,b in zip(v,B[i])]
            else:
                B[i]=[(a*pow(u,-1,p))%p for a in v]
                break
        else:return False
    return True
T=[[[]]]
total=0
for n in range(2,13):
    T=extend(T)
    if n==2:continue
    peak=0
    for g in T:
        d=distinct(g)
        for index in range(1<<(n-1)):
            k=(index*1987)%(1<<(n-1))
            s=[1-2*((k>>j)&1) for j in range(n)]
            if criterion(g,s,d):
                peak=max(peak,index)
                total+=1
                break
        else:raise ValueError((n,g,d))
    print(n,len(T),peak,flush=True)
print('total',total)
