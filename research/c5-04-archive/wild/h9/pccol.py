from pcdef import *
from pa9 import types9
from collections import defaultdict
import numpy as np
def insert(rows,ix,val,other=None):
 if other is not None:
  j=np.flatnonzero(other)
  ix=np.r_[ix,j];val=np.r_[val,other[j]]
 rows.idx.append(np.asarray(ix,dtype=np.int32));rows.val.append(np.asarray(val,dtype=float));rows.r.append(rows.r[-1]+len(ix))
def addpc(Y):
 n=Y.n;h=9;t=(n-h)//3
 sy=Y.sy;old=len(sy.one)
 options=groups(h,t,1)
 cost=defaultdict(list)
 for band,H,U,I in Y.byband:
  star=band==28
  N={x:sy.names.index(('types',band,k))+1 for k,(x,_,__)in enumerate(types9())}
  idx=defaultdict(list)
  dims=[]
  for k,p in enumerate(options):
   for A in (sorted(set(p))if star else [min(p)]):
    i=sy.d;sy.d+=1;sy.names.append(('pc',band,k,A))
    cost[p].append(i)
    insert(sy.ge,[i],[1])
    s=sorted(a for a,b,c in p);s.remove(A[0]);row=(A[0],*s)
    idx[row].append(i)
    q,d=cov(p,A)
    def marks(i):return int(i!=0)+int(i>1)+int(i>t-2)+int(i>t-1)
    def pfilter(g):return [sum(w for (a,j,z),w in g.items()if a==3 and marks(j)==l)for l in range(len(U))]
    dims.append((i,p.count((2,0,0)),p.count((1,0,1)),p.count((1,1,0)),
      sum(max(0,(j-a-z)//2+1)for a,j,z in p),int(A==(2,0,0)),int(A==(1,0,1)),
      *pfilter(q),*pfilter(d)))
  for a,j in N.items():
   ids=idx[a];insert(sy.eq,ids+[j],[1]*len(ids)+[-1])
  mat=np.array(dims).T
  v=mat[0]
  def add(R,val,x):
   keep=val!=0;insert(R,v[keep],val[keep],-x)
  P=H[0][0,0]
  for k,r in [(1,36),(2,9)]+([(5,8),(6,1)]if star else []):add(sy.eq,mat[k],r*P)
  add(sy.ge,-mat[3],-3*t*P)
  add(sy.ge,mat[4],3*t*P)
  for j,u in enumerate(U):
   add(sy.eq,mat[7+j],84*(u@H[0][0]))
   if star:add(sy.eq,mat[7+len(U)+j],84*(u@(H[0][4]+H[1][4])))
 for p,v in cost.items():insert(sy.ge,v,[-1]*len(v),sy.one*(n*wt(h,t,p)/tot(n+1)))
 sy.one=np.pad(sy.one,(0,sy.d-old))
 return old

