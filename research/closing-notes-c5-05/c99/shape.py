import sys,itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix
from functools import lru_cache
from math import comb
from collections import Counter
from time import perf_counter

# types -1 = inside S, 0..7 = t
def hist(s):
    def rec(i,k,m,u,a):
        if min(k,m,u)<0 or m>k*i or u>i*m or m*m>k*u: return
        if k==0:
            if m==u==0:yield a
            return
        if i==0:
            if m==u==0:yield a|{0:k}
            return
        for j in range(min(k,m//i,u//(i*i)),-1,-1):
            yield from rec(i-1,k-j,m-j*i,u-j*i*i,a|{i:j} if j else a)
    yield from rec(7,99-s,7*s//2,s*(s-22)//2,{-1:s})

def fit(s,h,sec=0.5,relax=False,details=False):
    types=sorted(h); other=types[1:]
    @lru_cache(None)
    def profiles(i):
        n=7 if i==-1 else 14-2*i
        z=s-22 if i==-1 else s-8*i
        def rec(q,n,z,w):
            if not n:
                if not z:yield w | {-1:14-(7 if i==-1 else 14-2*i)}
                return
            if q>=len(other) or other[q]*n>z or other[-1]*n<z: return
            j=other[q]
            for m in range(min(n,h[j]-(i==j))+1):
                yield from rec(q+1,n-m,z-m*j,w | {j:m})
        return list(rec(0,n,z,{}))
    col=[]; rhs={}
    def var(d):col.append(Counter(d))
    for i in types:
        rhs[i]=h[i]
        for p in profiles(i):
            p=Counter(p)
            d={i:1}
            for j in types:
                d['edges',i,j]=p[j]
                d['paths',j,j]=comb(p[j],2)
                for k in types:
                    if j<k:d['paths',j,k]=p[j]*p[k]
            var(d)
        if not profiles(i):return 'rows'
    for j,k in itertools.combinations_with_replacement(types,2):
        rhs['paths',j,k]=2*(comb(h[j],2) if j==k else h[j]*h[k])
        rhs['edges',j,k]=rhs['edges',k,j]=0
    for abc in itertools.combinations_with_replacement(types,3):
        if abc.count(-1) not in (0,2):continue
        if any(h[i]<abc.count(i) for i in abc):continue
        d=Counter()
        for (i,j) in itertools.combinations(abc,2):
            d['edges',i,j]-=1;d['edges',j,i]-=1;d['paths',i,j]+=1
        var(d)
    e=list(rhs); A=csc_matrix([[d[k] for d in col] for k in e],dtype=float);b=np.array([rhs[k] for k in e])
    r=milp(np.zeros(len(col)),integrality=0 if relax else 1,constraints=LinearConstraint(A,b,b),options={'time_limit':sec,'mip_rel_gap':0})
    if r.success and details:
        print(h,len(col)); print([(int(round(float(x))), {k:v for k,v in d.items() if v and (not isinstance(k,tuple) or k[0]=='edges')}) for x,d in zip(r.x,col) if x>1e-6])
    return ('pass','time','no','unb','err')[r.status]

if __name__=='__main__':
    for s in map(int,sys.argv[1:]):
        H=list(hist(s))
        print(s,len(H),Counter(h.get(0,0) for h in H),flush=True)
        H=[h for h in H if h.get(0) or s in (36,38,58,60)]
        if len(H)>40:continue
        for h in H:
            t=perf_counter(); r=fit(s,h,sec=1.)
            print(s,h,r,round(perf_counter()-t,2),flush=True)
