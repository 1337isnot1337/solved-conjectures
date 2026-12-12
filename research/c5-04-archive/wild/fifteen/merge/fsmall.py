import numpy as np
from itertools import product
from math import comb
from functools import cache
import sys, time
import scipy.sparse as sp
import scipy.optimize as so
from collections import defaultdict
@cache
def vectors(lim,k):
 if not lim:return ((),)if k==0 else ()
 return tuple((t,*w)for t in range(min(lim[0],k)+1)for w in vectors(lim[1:],k-t))
ab=[(r,i)for r in (0,1)for i in range(5)]
def states(m):
 v=[(m-r)//2+1 for r in (0,1)]
 W=[vectors((k,)*n,k) for k,n in zip([15-m,m],v)]
 return [u+(0,)*(5-v[0])+w+(0,)*(5-v[1]) for u,w in product(*W)if sum(j*k for j,k in enumerate(u))+sum(j*k for j,k in enumerate(w))==comb(m,2)]
def letters(m,W):
 for j in range(5):
  if W[j]==0:continue
  cap=tuple(w-int(k==j) if 2*t+r<m else 0 for k,((r,t),w)in enumerate(zip(ab,W)))
  for v in vectors(cap,m):
   x=list(W);x[j]-=1;x[j+5]+=1
   for i,t in enumerate(v):
    if t:x[i]-=t;x[i+1]+=t
   yield tuple(x),j,v
def swap(m,x):
 y=[0]*10
 for (r,j),t in zip(ab,x):
  if t:y[5*(1-r)+j+r+7-m]=t
 return tuple(y)
def tag(x):return (sum(i*v for i,v in enumerate(x[5:])),x[2],x[7],x[3])
class Setup:
 def __init__(self):
  I=[];J=[];V=[];rhs=[]
  self.col={};self.nodes={}
  def loc(m,x):
   if m>7:x=swap(m,x);m=15-m
   return self.col.setdefault((m,x),len(self.col))
  def row(mp,b=0):
   for i,n in mp:
    if n:I.append(len(rhs));J.append(i);V.append(n)
   rhs.append(b)
  for k in range(6):
   self.nodes[k]=S=states(k)
   ids=[loc(k,x)for x in S]
   print(k,len(S),len(self.col),time.process_time(),flush=True)
   row([(a,1.)for a in ids],1.)
   links=defaultdict(list)
   for i,x in zip(ids,S):
    left=[]
    for y,j,v in letters(k,x):
     e=self.col.setdefault((k,x,y,j),len(self.col))
     links[y].append((e,j,v));left.append((e,j,v))
    row([(e,1)for e,_,_ in left]+[(i,-1)])
    for b in range(5):
     if x[b]:row([(e,15-k)for e,j,v in left if j==b]+[(i,-x[b])])
    for b,(r,t)in enumerate(ab):
     if x[b]*(k-r-2*t):row([(e,q[b]*(15-k))for e,j,q in left]+[(i,-x[b]*(k-r-2*t))])
   for y,ls in links.items():
    i=loc(k+1,y)
    row([(e,1)for e,_,_ in ls]+[(i,-1)])
    for b in range(5):
     if y[b+5]:row([(e,k+1)for e,j,v in ls if j==b]+[(i,-y[b+5])])
    for b,(r,t)in enumerate(ab):
     if t*y[b]:row([(e,q[b-1]*(k+1))for e,j,q in ls]+[(i,-y[b]*t*2)])
  self.nodes[6]=list(links)
  self.A=sp.coo_matrix((V,(I,J)),shape=(len(rhs),len(self.col))).tocsr()
  self.b=np.array(rhs)
  print(self.A.shape,self.A.nnz,time.process_time(),flush=True)
 def optimize(self,cost):
  c=np.zeros(len(self.col))
  for x in self.nodes[6]:c[self.col[6,x]]=cost(*tag(x))
  p=so.linprog(c,A_eq=self.A,b_eq=self.b,options={'threads':1},method='highs')
  print('done',p.status,p.fun,time.process_time(),flush=True)
  if p.status==0:
   vals=[(tag(x),round(5005*p.x[self.col[6,x]],4))for x in self.nodes[6]if p.x[self.col[6,x]]>1e-7 and sum(tag(x)[2:])==0]
   print('nonz',vals,flush=True)
  return p
if __name__=='__main__':
 q=Setup()
 for maxh in (3,4,5):
  q.optimize(lambda h,j,d,e:(not d+e and h<=maxh))

