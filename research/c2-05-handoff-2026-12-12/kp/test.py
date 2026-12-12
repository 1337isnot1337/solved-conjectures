from itertools import combinations
import random,sys,collections
import numpy as np
from scipy.optimize import linprog
random.seed(503104)
def sample(n,lo,hi,rho):
    V=list(range(n))
    S=[sum(1<<i for i in t) for r in range(lo,hi+1) for t in combinations(V,r)]
    masks=range(0,2**n,2)
    covers={}
    for e in S:
        covers[e]=sum(1<<(m//2) for m in masks if m&e in (0,e))
    full=(1<<(1<<(n-1)))-1
    while True:
        E=[]; rem=full
        for e in sorted(S,key=lambda e:random.random()*rho**e.bit_count()):
            if rem&covers[e]:
                E.append(e);rem&=~covers[e]
            if not rem:break
        if rem:
            yield [];continue
        random.shuffle(E)
        pre=[0]
        for e in E:pre.append(pre[-1]|covers[e])
        keep=[];done=0
        for i in reversed(range(len(E))):
            if pre[i]|done!=full:
                keep.append(E[i]);done|=covers[E[i]]
        yield sorted(keep)
def arcs(V,E):
    return [(i,j,(e&f).bit_length()-1) for i,e in enumerate(E) for j,f in enumerate(E[:i]) if (e&f).bit_count()==1]
def lp(n,E,A):
    P={(i,v):d for d,(i,v) in enumerate((i,v) for i,e in enumerate(E) for v in range(n) if e>>v&1)}
    M=np.zeros((len(A)+len(E),len(P)))
    b=np.zeros(len(A)+len(E));b[:len(E)]=-1
    for (i,v),j in P.items():M[i,j]=-1
    for k,(i,j,v) in enumerate(A): M[k+len(E),P[i,v]]=M[k+len(E),P[j,v]]=1
    s=linprog(np.zeros(len(P)),A_ub=M,b_ub=b,bounds=(None,None),method='highs',options={'threads':1})
    if s.success:return [[(v,round(s.x[P[i,v]],3)) for v in range(n) if (i,v) in P] for i in range(len(E))]
    assert s.status==2,s
def run(count):
 for n,lo,hi in [(5,2,3),(6,2,4),(7,3,3),(7,2,4),(8,3,4),(9,3,5),(10,4,6)]:
    seen=set();bad=0
    for rho in [1.,.4,2.5]:
        gen=sample(n,lo,hi,rho)
        for i in range(count):
            E=next(gen)
            if not E:break
            fp=tuple(sorted((e.bit_count(),tuple(sorted(sum(1 for f in E if f&e==1<<v) for v in range(n) if e>>v&1))) for e in E))
            if fp in seen:continue
            seen.add(fp)
            z=lp(n,E,arcs(n,E))
            if z:
                bad+=1
                if bad==1: print('NO',n,lo,hi,E,z,flush=True)
    print(n,lo,hi,len(seen),bad,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
