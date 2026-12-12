from test import sample,lp,arcs
from itertools import combinations
import random,sys,collections
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def test(n,F):
 rows=[];cols=[];vals=[];err=[]
 r=0
 for c,b in F:
    for x in range(1<<n):
        if x&c!=b:continue
        for j in range(n):
            if c>>j&1:
                rows.append(r);cols.append((x&~(1<<j))*n+j);vals.append(1-2*(x>>j&1))
        r+=1
 A=coo_matrix((vals,(rows,cols)),shape=(r,n*(1<<n)))
 z=linprog(np.zeros(A.shape[1]),A_ub=A,b_ub=-np.ones(r),bounds=(None,None),method='highs',options={'threads':1})
 assert z.status in (0,2),z
 return z.success
def sat(n,k):
 S=[sum(1<<i for i in t) for r in range(1,k+1) for t in combinations(range(n),r)]
 B=[(s,b) for s in S for b in range(1<<n) if s&b==b]
 masks={p:sum(1<<x for x in range(1<<n) if x&p[0]==p[1]) for p in B}
 full=(1<<(1<<n))-1
 while True:
    seen=0;F=[]
    for e in sorted(B,key=lambda e:random.random()*0.45**e[0].bit_count()):
        if masks[e]&~seen:
            F.append(e);seen|=masks[e]
        if seen==full:break
    random.shuffle(F)
    for e in F[:]:
        t=0
        for f in F:
            if f!=e:t|=masks[f]
        if t==full:F.remove(e)
    yield F
for n in range(2,9):
 gen=sat(n,n)
 for i in range(300):
    F=next(gen)
    A=[(a,b,((c&d)&(x^y)).bit_length()-1) for a,(c,x) in enumerate(F) for b,(d,y) in enumerate(F[:a]) if ((c&d)&(x^y)).bit_count()==1]
    z=lp(n,[e for e,b in F],A)
    if z:
        print(n,'BAD',F,z,flush=True);break
 else:print(n,'ok',flush=True)
