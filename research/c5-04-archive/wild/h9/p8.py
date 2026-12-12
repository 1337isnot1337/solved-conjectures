import itertools as it
import numpy as np
from math import comb
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
from collections import defaultdict
def upper(n=39,T=11,u=8,cap=1,verbose=1):
 m=comb(n,2)
 def maxk(t):return min(cap*comb(t,3),comb(t,2))
 y=[];D=0
 def nxt():
  nonlocal D
  i=D;D+=1;return i
 y={ (t,k):nxt() for t in range(2,T+1)for k in range(maxk(t)+1)}
 f={}
 for t in range(2,T):
  for k in range(maxk(t)+1):
   for d in range(min(maxk(t+1)-k,cap*comb(t,2),3*t//2,3*(comb(t,2)-k))+1):
    f[t,k,d]=nxt()
 eq=[];le=[]
 def sumrow(vals):
  a=defaultdict(float)
  for i,x in vals:a[i]+=x
  return a
 def add(rows,vals,b=0):rows.append((sumrow(vals),b))
 add(eq,[(y[2,0],1)],1)
 for t in range(2,T):
  for k in range(maxk(t)+1):
   v=y[t,k];idx=[(z,d)for (s,b,d),z in f.items()if (s,b)==(t,k)]
   add(eq,[(i,1)for i,d in idx]+[(v,-1)])
   add(eq,idx+[(v,-3*(comb(t,2)-k)/(n-t))])
  for b in range(maxk(t+1)+1):
   v=y[t+1,b];idx=[(z,d)for (s,k,d),z in f.items()if (s,k+d)==(t,b)]
   add(eq,[(i,1)for i,d in idx]+[(v,-1)])
   add(eq,idx+[(v,-3*b/(t+1))])
   if not b:continue
   w=next(i for i in range(3,t+2)if maxk(i)>=b)
   add(le,[(i,t+1)for i,d in idx if d==0]+[(v,w-t-1)])
   for d0 in {1,2,3,4,5,6,7,8,9}:
    # The number of incidences on r vertices is <= b+3*C(r,2)
    M=max(min(3*b,b+3*comb(r,2),2*b+cap*comb(r,3),r*min(b,3*t//2))-d0*r for r in range(t+2))
    add(le,[(i,(t+1)*(d-d0))for i,d in idx if d>d0]+[(v,-M)])
   if cap==1:
    add(le,[(i,(t+1)*comb(d,2))for i,d in idx]+[(v,-2*comb(b,2))])
   if cap==1 and b>=2:
    # at most two vertices common to b distinct triples
    add(le,[(i,t+1)for i,d in idx if d==b]+[(v,-(1 if b>=4 else 2))])
 def build(rows):
  data=[];ia=[0];ja=[];rhs=[]
  for a,b in rows:
   ja.extend(a.keys());data.extend(a.values());ia.append(len(ja));rhs.append(b)
  return csr_matrix((data,ja,ia),shape=(len(rows),D)),np.array(rhs)
 A,b=build(eq);B,l=build(le)
 obj=np.zeros(D);obj[y[u,0]]=-1
 z=linprog(obj,A_ub=B,b_ub=l,A_eq=A,b_eq=b,method='highs-ds',options={'threads':1})
 print(n,T,u,cap,z.status,z.fun,D,flush=True)
 if not z.success:return
 if verbose:
  for t in range(2,u+1):print(t,np.round([z.x[y[t,j]]for j in range(min(maxk(t),7)+1)],5))
 return z
if __name__=='__main__':upper()
