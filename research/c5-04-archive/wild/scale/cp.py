from math import comb,prod
from functools import cache
from itertools import combinations
from collections import Counter
from scipy.optimize import linprog
import numpy as np
from sys import argv
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options")
n=45
t=n//3
def pm(s):
 return prod(1/comb(n-i*3-1,2)for i in range(s))
@cache
def images(k):
 edges=[(i,j)for j in range(k)for i in range(j+1)]+[(k,j)for j in range(k)]
 size=[3]*k+[1]
 chosen={}
 def go(s):
  if s==len(edges):yield chosen;return
  i,j=edges[s]
  for a in range((size[i]//2 if i==j else min(size[i],size[j]))+1):
   if a and i==k and chosen.get((j,j)):continue
   chosen[(i,j)]=a
   size[i]-=a;size[j]-=a
   yield from go(s+1)
   size[i]+=a;size[j]+=a
  del chosen[(i,j)]
 pairs={0:[],2:[(0,1)],3:[(0,1),(1,2)],4:[(0,1),(2,3)]}[k]
 kind=Counter()
 for D in go(0):
  a=sum(D[i,i]for i in range(k))
  b=sum(D[k,j]for j in range(k))
  z=sum(D.values())-a-b
  eff=sum((D[i,j]+2*D[i,i]==D[i,j]+2*D[j,j]==3)for i,j in pairs)
  fk=tuple((sum(int(bool(mask>>i&1))for i in range(k)),int(mask>>k&1),sum(size[i]for i in range(k+1)if mask>>i&1),sum(size))for mask in range(2**(k+1))if not any(v and (mask>>i&1)!=(mask>>j&1)for (i,j),v in D.items()))
  key=(a,b,z,sum(D[e]for e in pairs),eff,*((D[1,1],D[k,1])if k==3 else ()),tuple(sorted(fk)))
  kind[key]+=1
 return list(kind)
@cache
def cuts(k):
 N=n-3*k
 s=N//3
 R=[]
 for sig in images(k):
  *w,fk=sig
  d=Counter()
  for i,r,f,g in fk:
   for j in range(3,8):
    gap=3*(j-i)
    if j%2!=r or gap<f or gap>N or gap-f>N-g:continue
    p=(N-g)//2
    assert (gap-f)%2==0 and (N-g)%2==0
    prob=comb(s,j-i)*comb(p,(gap-f)//2)/comb(N,gap)
    assert 0<prob<=1
    d[(j,i,f,g)]+=prob
  R.append(d)
 return R
def trial(k,fn,omit=0,relax=0,detail=False):
 pairs={0:[],2:[(0,1)],3:[(0,1),(1,2)],4:[(0,1),(2,3)]}[k]
 target=[n,3*k,3*k,9*comb(k,2),9*len(pairs),len(pairs)]+([3,3]if k==3 else [])
 A=[[1,*sig[:-1]]for sig in images(k)]
 x=np.array([sum(prob*fn(k,*key)for key,prob in d.items())*(1-omit*int(row[5]>0))for row,d in zip(A,cuts(k))])
 def lp(y):
  ub=np.array(A).T
  if relax:ub=ub[:4]
  res=linprog(y,A_eq=ub,b_eq=target[:len(ub)],options={'threads':1})
  assert res.success
  if detail:print([(A[i],round(a,2),round(x[i],4))for i,a in enumerate(res.x)if a>1e-5])
  return res.fun
 return lp(x),-lp(-x)
if __name__=='__main__':
 for k in (0,2,3,4):
  print('k',k,len(images(k)),len({key for d in cuts(k)for key in d}))
  for o in [0,1]:
   print('omit',o,trial(k,lambda *args:1,o,detail='p'in argv and o==1))
   print([tuple(round(i,5)for i in trial(k,lambda _,r,*e:int(j==r),o))for j in range(3,8)])

