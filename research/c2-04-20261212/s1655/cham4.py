from cham3 import *
import numpy as np
from scipy.optimize import linprog
import scipy.sparse as sp

def cals(L):
 sign=np.zeros((len(L),len(P)),int)
 f=sign.copy()
 for k,z in enumerate(L):
  _,c=D(z)
  for i,(x,y) in enumerate(P):
   f[k,i],sign[k,i]=c[x][y]
 return f,abs(sign),np.sign(sign.sum(0))
Pc={t:i for i,t in enumerate(P)}
def steps(path):return [Pc[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])]
def cycles(L,m=3):
 f,g,sign=cals(L)
 for x,y,z in I.combinations_with_replacement(range(9),3):
  t=(x,y,z)
  if (sign[steps(t)]>0).sum()%2:yield t
 if m>3:
  for k in range(4,m+1):
   for w in I.combinations(range(9),k-1):
    for h in I.permutations(w[1:]):
     if h[0]>h[-1]:continue
     t=(w[0],)+h
     if not (sign[steps(t)]>0).sum()%2:
      for j in range(len(t)):yield t[:j]+t[j: j+1]+t[j:]
   for w in I.combinations(range(9),k):
    for h in I.permutations(w[1:]):
     if h[0]>h[-1]:continue
     t=(w[0],)+h
     if (sign[steps(t)]>0).sum()%2:yield t
def lpsetC(L,C,prec=False):
 f,g,sign=cals(L)
 n=len(P);h=len(L);N=h*9+sum(len(t) for t in C)
 ii=[];jj=[];ss=[];rhs=[];tag=[]
 def row(ws,u,note):
  for j,x in ws:
   if x:ii.append(len(rhs));jj.append(j);ss.append(x)
  rhs.append(u);tag.append(note)
 for k,z in enumerate(L):
  for i,(x,y) in enumerate(P):
   row([(9*k+x,-1),(9*k+y,-1)],-f[k,i],(k,x,y))
  row([(9*k+j,1) for j in range(9)],sum(z[1:]),(k,))
 a=h*9
 for t in C:
  Y=steps(t)
  row([(a+i,-1) for i in range(len(t))],-1,(t,))
  for k in range(len(L)):
   row([(9*k+j,-2) for j in t]+[(a+j,g[k,y]) for j,y in enumerate(Y)],-sum(f[k,Y]),(k,t))
  a+=len(t)
 mat=sp.coo_matrix((ss,(ii,jj)),shape=(len(rhs),N)).tocsc()
 r=linprog(np.r_[np.ones(h*9),np.zeros(N-h*9)],mat,rhs,options={'threads':1})
 if prec and not r.success:
  b=linprog(rhs,A_ub=-mat.T,b_ub=np.zeros(N),A_eq=np.ones((1,len(rhs))),b_eq=[1],options={'threads':1})
  print(b.fun,[(u,round(w/abs(b.fun),3)) for u,w in zip(tag,b.x) if w>1.e-7])
 return r
if __name__=='__main__':
 for k,l in enumerate(reduce_fan()):
  if k not in (17,21,22,24,25,26,27,28,30,34,35,36,37,38,39,42):continue
  c=list(cycles(l,3));r=lpsetC(l,c,k==17)
  print(k,len(c),r.success,flush=True)
