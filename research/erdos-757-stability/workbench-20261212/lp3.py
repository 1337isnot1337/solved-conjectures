import itertools as it
from collections import Counter
from functools import cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

colors=range(3)
def partitions(cap,M=-1):
    if sum(cap)==0:
        yield []
        return
    # group same T neighbor on 1,2,3 spokes. For two and three contacts, at most one common T per pair? two pairs allowed.
    for s in range(M,8):
        if s<=0:continue
        rest=tuple(j-int(s>>i&1) for i,j in enumerate(cap))
        if min(rest)<0:continue
        for P in partitions(rest,s):
            yield [s]+P

def pieces():
  seen=set()
  for prof in it.combinations_with_replacement([(d,c) for d in (2,3) for c in range(d)],3):
    caps=[d-1-c for d,c in prof]
    for P in partitions(caps):
      D=[(2,3) if p.bit_count()<=2 else (3,) for p in P]
      for q in it.product(*D):
        # Leg label = 2 or 3 private when all ends unchosen.
        tab=tuple(sorted(zip(P,q)))
        if (prof,tab) in seen:continue
        seen.add((prof,tab))
        yield prof,tab

def tc(d,r,c):
    return ('T',d,r,c)
def xc(d,b,t,u,v):
    return ('X',d,b,t,u,v)
def add(ctr,k,a=1):ctr[k]+=a

def columns(regular=False):
  for prof,tab in pieces():
    if regular and any(d==2 for d,c in prof):continue
    A=Counter()
    for i,(d,c) in enumerate(prof):
        A[tc(d,1,c)]+=1
        A['CT']+=sum(q==3 and (p>>i&1) for p,q in tab)
        for j,(D,B) in enumerate(prof):
            if i==j:continue
            L=[q-int(p>>i&1) for p,q in tab if p>>j&1]
            mu=1+L.count(1)
            x=xc(D,B,mu,L.count(2),L.count(3))
            A[x]+=1
    yield (prof,tab),A
  for d in ((3,) if regular else (2,3)):
    for r in range(1,d+1):
        for c in range(d-r+1):
            k=tc(d,r,c)
            A=Counter(dict(p=3-11+2*d/3,T=1,Def=3-d,B=d-r-c,V=1))
            A[k]=-(r==1)
            A['P'+str(r)]=-2*r
            if r==2:A['CT']-=d-r-c
            yield k,A
    for b in range(d+1):
      for t in range(d-b+1):
        for u in range(d-b+1-t):
            v=d-b-t-u
            k=xc(d,b,t,u,v)
            A=Counter(dict(p=3+2*d/3,B=-2*b,V=1,Def=3-d,P1=t,P2=u,P3=v))
            A[k]=-t
            yield k,A
def solve(reg=False,show=True):
  T=dict(columns(reg));keys=list(T)
  def row(k):return [v[k] for v in T.values()]
  def rows(K):
    return csc_matrix([row(k) for k in K])
  names=list(set().union(*(set(v) for v in T.values()))-{'p','CT','Def','V','T'})
  A=rows(['T']+names)
  C=np.array(row('p'))
  res=linprog(C,A_eq=A,b_eq=[1]+[0]*len(names),A_ub=[row('CT'),7*np.array(row('Def'))-3*np.array(row('V'))],b_ub=[0,0],method='highs')
  if show:
    print(len(T),len(names),res.fun,res.message)
    if res.success:
        for a,b in zip(res.x,keys):
            if a>1e-7:print(round(a,4),b)
  return res
if __name__=='__main__':
  solve(True)
  solve(False)
