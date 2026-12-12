import numpy as np
from math import factorial,comb
from functools import lru_cache
from itertools import combinations_with_replacement
rng=np.random.default_rng(912)
@lru_cache(None)
def tables(n):
    t=[]
    states={():0}
    for i in range(n):
        nxt={v:j for j,v in enumerate(combinations_with_replacement(range(n),i+1))}
        t.append(np.array([[nxt[tuple(sorted(x+(c,)))] for c in range(n)] for x in states]).ravel())
        states=nxt
    Y=np.array([np.bincount(x,minlength=n) for x in states])
    f=np.prod(np.take([factorial(i) for i in range(n+1)],Y),axis=1)
    s=(Y==1)
    norm=np.array([factorial(k)/max(1,k**k)/comb(n,k) for k in range(n+1)])
    tests=np.array([[comb(x,n-k) for x in range(n+1)] for k in range(n+1)])*norm[:,None]
    return t,Y,f,s,tests
def scores(A):
    n=len(A)
    t,y,f,s,m=tables(n)
    q=1.
    for h,row in zip(t,A):
        q=np.bincount(h,np.multiply.outer(q,row).ravel())
    v=f*q*q
    dust=np.bincount(s.sum(1),v,minlength=n+1)
    chain=m@dust
    single=v@s/v.sum()
    g=(1-1/n)**(n-1)
    d=f*q/q[s.all(1)][0]
    return np.r_[chain[2:]/chain[1:-1],chain[-1]/chain[0],g/max(single),g/min(single),np.max(d[s.sum(1)==n-2])]
def generate(n):
    p=np.eye(n)
    t=rng.integers(6)
    if t in [0,1]:
        c=rng.integers(2,6)
        w=rng.dirichlet(np.ones(c)*2) if t else np.ones(c)/c
        return sum(a*p[rng.permutation(n)] for a in w)
    elif t==2:
        m=rng.integers(1,n)
        p[:m,:m]=1/m
        if m+1<n:p[m:,m:]=1/(n-m)
        for i in range(rng.integers(1,n+1)):
            a,b=rng.choice(n,2,False)
            z=rng.random()
            p[[a,b]]=z*p[[b,a]]+(1-z)*p[[a,b]]
        return p
    elif t==3:
        p=np.triu(np.ones_like(p),-1)
        p=p*(rng.exponential(size=p.shape)+.1)
    elif t==4:
        p=sum(p[rng.permutation(n)] for i in range(4))*(rng.random(p.shape)+.1)
    else:
        p=rng.random(p.shape)**3
    for k in range(400):
        p/=p.sum(1)[:,None]
        p/=p.sum(0)
        if k%8==0 and max(abs(p.sum(1)-1))<1.e-12:return p
    return np.eye(n)
if __name__=='__main__':
 for n in range(3,10):
    b=np.zeros(n+3)
    for j in range(800 if n<8 else 200):
        A=generate(n)
        score=scores(A)
        if max(score[:-2])>1.000001 and max(score[:-2])>max(b[:-2]):
            np.save('counter%d'%n,A)
        b=np.maximum(b,score)
    print(n,b,flush=True)

