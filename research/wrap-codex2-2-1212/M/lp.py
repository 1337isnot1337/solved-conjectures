import numpy as np
import scipy.optimize as op
import scipy.sparse as sp
from functools import lru_cache
from math import ceil
N=26
D=92
@lru_cache(None)
def coeff(a,b):
 if a:
  p=coeff(a-1,b)
  return np.convolve(p,[2/3,1/3])
 if b:
  return np.convolve(coeff(0,b-1),[1/3,2/3])
 return np.array([1.])
@lru_cache(None)
def tail(a,b):
 return np.cumsum(coeff(a,b)[::-1])[::-1]
def prob(a,b,c):
 j=1+(a+2*b+c)//2
 return tail(a,b)[j] if j<=a+b else 0.
def table(i,c):
 z=np.zeros((3*i+1,D+1))
 u=np.arange(D+1)
 for f in range(i+1):
  for b in range(i-f+1):
   for a in range(i-b-f+1):
    x=a+2*b+3*f
    if x*2<3*i-c:continue
    z[3*i-x]=np.maximum(z[3*i-x],np.array([prob(a+y,b,f+c) for y in range(D+1)]))
 return z
allp=[[table(i,c) for c in range(3)] for i in range(N)]
def solve(d=0,relax=3):
 r=[];co=[];da=[];rhs=[]
 def add(e,b=0):
  for k,v in e.items():
   if v:r.append(len(rhs));co.append(k);da.append(v)
  rhs.append(b)
 w=4*N
 for i in range(N):
  if i<N-1:add({w+i:-1,w+i+1:1})
  add({3*N+i:-1,3*i:1,3*i+1:1,3*i+2:1})
  add({3*N+i:-1,3*i+1:3})
  for c in range(3):
   p=allp[i][c];p=p.copy()
   p[3*i+c-np.arange(3*i+1)[:,None]+np.arange(D+1)[None,:]<d]=0
   for l in range(len(p)):
    if 2*(3*i-l)<3*i-c:continue
    indices=np.where(np.logical_and(p[l]>=np.maximum.accumulate(p[l,::-1])[::-1],p[l]>0))[0]
    for y in [*indices,3*N]:
     e={3*i+c:-1,w+i:-l}
     for j in range(i+1,N):
      mult=min(relax,y)
      if relax==1.5:mult=min(y,(3*(j-i)+c)//2-(3*(j-i-1)+c)//2)
      e[w+j]=mult
      y-=mult
      if y<=0:break
     add(e, -float(p[l,indices[0]]) if False else 0.)
     # replace
     rhs[-1]=-float(p[l,int(sum(val for col,val in e.items() if col>w+i)+y)]) if int(sum(val for col,val in e.items() if col>w+i)+y)<=D else 0.
 obj=np.zeros(5*N);obj[3*N:4*N]=1
 res=op.linprog(obj,A_ub=sp.csr_matrix((da,(r,co)),shape=(len(rhs),len(obj))),b_ub=np.array(rhs),method='highs')
 print(d,relax,round(res.fun,5),np.round(res.x[3*N:3*N+9],3),np.round(res.x[4*N:4*N+9],4),flush=True)
for d in [0,4,6,8,10,12,15,17,20,24]:
 for r in [3,1.5,1]:solve(d,r)
