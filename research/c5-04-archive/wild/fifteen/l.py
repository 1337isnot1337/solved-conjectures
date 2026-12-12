from collections import Counter,defaultdict
import numpy as np, scipy.optimize as so,scipy.sparse as sp
import time,sys,math
def read(path):return [list(map(int,s.split()))for s in open(path)]
NP=read('pat')
P=[row[2:] for row in NP];A=[row[0]for row in NP];B=[row[1]for row in NP]
N=len(P);sub=read('sub')
ex={(i,t):np.array(z,dtype=int)for i,t,*z in read('ext')}
pr=np.loadtxt('prob',int)
assert not any(-1 in s for s in sub)
sets=[[i for i in range(32768)if i.bit_count()==k] for k in (3,6)]
def sums(j):
 while True:
  yield j
  if not j:return
  j=(j-1)&x # not used
def mon(i,k):
 u=k
 while True:
  yield sub[i][u]
  if not u:break
  u=(u-1)&k
def inc(i,d):return Counter(ex[i,0][j]for j,m in enumerate(sets[0])if m&d==d)
def add(v,t):
 for k,b in t.items():v[k]+=b
def mat(rows,ncol):
 sz=sum(len(d)for d,x in rows)
 ijs=np.empty((2,sz),dtype=np.int32);data=np.zeros(sz,dtype=float)
 rhs=[]
 k=0
 for i,(d,x) in enumerate(rows):
  for a,v in d.items():
   ijs[:,k]=(i,a);data[k]=v;k+=1
  rhs.append(x)
 return sp.coo_matrix((data,(ijs[0],ijs[1])),shape=(len(rows),ncol)).tocsr(),np.array(rhs)
