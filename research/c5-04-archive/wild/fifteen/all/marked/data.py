import numpy as np
from itertools import combinations
from collections import Counter
from pathlib import Path
from scipy import sparse as sp
from scipy import linalg as la
from scipy import optimize as so
import time,sys
def read(path):
 return [list(map(int,l.split()))for l in Path(path).read_text().splitlines()]
groups,*keys=read('classes')
nn=len(keys)
a,b,u,v,idx=np.array(keys).T
diags=np.flatnonzero(a==b)
assert len(diags)==len(groups)
def orbit(s):
 return s.bit_count(),(s>>14)&1, sum((s>>(2*j))&3==3 for j in range(7))
cs=[[16],[12,4],[6,10],[8,8],[8,4,4]]
def firstmom(cycle):
 d=np.zeros(len(groups))
 i=0
 m=[[]for _ in range(2)]
 def coord(j):return [0,1<<14][j]if j<2 else 1<<(j-2)
 for z in cycle:
  for r in range(2):
   for j in range(r,z,2):
    m[r].append(coord(i+j)|coord(i+(j+1)%z))
  i+=z
 ord=[orbit(x)for x in groups]
 for q,w in zip(m,[1,14]):
  for t in q[1:]: pass
  ss=next(t for t in q if t.bit_count()==1)
  oth=[t for t in q if t!=ss]
  for t in oth:d[ord.index(orbit(ss+t))]+=w
  for l in combinations(oth,3):d[ord.index(orbit(sum(l)))]+=w
 def sets(k):return (sum(1<<p for p in v)for v in combinations(range(15),k))
 quan=Counter(orbit(s)for k in (3,6)for s in sets(k))
 return d/[quan[t]for t in ord]
cyclevals=np.array([firstmom(cyc) for cyc in cs]).T
def mat(lines):
 out=[];rhs=[]
 for t in lines:
  p=np.zeros(nn);p[t[::2]]=t[1::2]
  out.append(p)
 return np.asarray(out)
def setup():
 rows=read("design")
 design=mat([l[3:]for l in rows])
 for r,(s,k,j,*_)in enumerate(rows):
  design[r,diags[s]]-=3 if k==2 else 24
  if k==3:design[r,j]+=4
 rows=read("incl")
 incl=mat([l[2:]for l in rows])
 coeff=np.array([105/455 if l[0]==3 else 525/5005 for l in rows])
 pk=np.array([l[1]for l in rows])
 incl*= (coeff/incl.sum(axis=1))[:,None]
 return design,pk,incl
def psds():
 seq=iter(read("gram7.txt"))
 for n,*sh in seq:
  Z=mat([next(seq)for _ in range(n*(n+1)//2)])
  r,c=np.tril_indices(n)
  d=Z[r==c][:,diags].sum(axis=1)
  assert np.all(d>0)
  yield sh,n,Z/np.sqrt(d[r]*d[c])[:,None]
def comp(z,n):
 r,c=np.tril_indices(n)
 a=np.zeros((n,n));a[r,c]=a[c,r]=z;return a
if __name__=='__main__':
 print('cyclevals',cyclevals.round(4))
 s,*x=read('actual.txt')
 J,P,K=setup()
 print('keys',nn,J.shape,K.shape,len(set(P)),time.process_time())
 for v in x[:2]:
  y=v/(np.array(s)*15)
  print('res',np.max(abs(J@y)),np.max(abs(y[diags]-cyclevals[:,0])))
  W=K@y
  allx=Counter()
  for i in set(P):allx[i]=np.ptp(W[P==i])
  print('incl',allx.most_common(4))
  aa=[la.eigvalsh(comp(R@y,n))[0]for sh,n,R in psds()]
  print("psd",min(aa),np.sum(np.array(aa)<-1.e-9),time.process_time())

