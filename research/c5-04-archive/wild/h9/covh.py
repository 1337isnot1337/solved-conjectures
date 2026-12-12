from setup7 import *
from itertools import product
from joint_transfers import supports
from cut_transfer import rooted
import numpy as np
import pickle
from collections import defaultdict
def samples(n,h):
 t=(n-h)//3
 groups=[(0,j)for j in range(1,t+1)]+[(k,j) for k in range(3,h//2+1,3)for j in range(t+1)]
 return groups
@cache
def cells(n,h,a,b,l):
 t=(n-h)//3;k=n//2
 m=(l,a-l,b-l,h-a-b+l)
 denom=W(t)*comb(n,h)*factorial(h)//prod(factorial(i) for i in m)
 rows={}
 for i in product(range(t+1),repeat=3):
  if sum(i)>t:continue
  idx=(*i,t-sum(i))
  sizes=tuple(z+3*j for z,j in zip(m,idx))
  key=sizes[0]+sizes[1],sizes[0]+sizes[2],sizes[0]
  if min(key[:2])==0:continue
  assert key not in rows
  coeff=prod(comb(s,l)*W(k)for s,l,k in zip(sizes,m,idx))/denom
  same=0
  if sum(s%2 for s in sizes)==1 :
   same=factorial(k)//prod(factorial(s//2)for s in sizes)
  rows[key]=((idx[0]+idx[1],idx[0]+idx[2]),coeff,same)
 return rows
@cache
def kernels(n):
 types=list(rooted((n+1)//2))
 main=sorted(set((s,h,i,j)for T in types for (s,h,i,j,l) in supports(T) if (2*s-i)%3==0 and 3<=2*s-i<=n-3))
 X=np.zeros((len(types),len(main)))
 K={p:i for i,p in enumerate(main)}
 for i,t in enumerate(types):
  for (s,h,a,b,_),mult in supports(t).items():
   if (s,h,a,b)in K:X[i,K[s,h,a,b]]+=mult
 d=defaultdict(lambda:np.zeros(len(main)))
 for a0,(s,inside,alpha,mate) in enumerate(main):
  a=2*s-alpha
  inner=inside-(alpha+mate==2)
  across=2*(s-inside)-(alpha+mate==1)
  outer=(n+1)//2-2*s+inside-(alpha+mate==0)
  for b in range(3,n-2,3):
   for u in range(min(b//2,inner)+1):
    for v in range(max(0,b//2-u-outer),min(across,b//2-u)+1):
     w=b//2-u-v
     I=2*u+v+(b%2)*mate
     d[a,b,I][a0]+=comb(inner,u)*comb(across,v)*comb(outer,w)
 keys=list(d);p=X@np.stack(list(d.values())).T
 return types,{key:row for key,row in zip(keys,p.T)}
def compute(n,h):
 q=base/f'bank{n}_{h}.pkl'
 if q.exists():return pickle.load(q.open('rb'))
 g=samples(n,h);idx={k:i for i,k in enumerate(g)}
 t=(n-h)//3
 mu=np.array([n*comb(t,j)*comb(n//2,(a+3*j)//2)/comb(n,a+3*j)for a,j in g])
 types,res=kernels(n)
 C=np.zeros((len(types),len(g),len(g)))
 M={}
 for a in range(0,h//2+1,3):
  for b in range(a,h//2+1,3):
   for l in range(a+1):
    p=comb(a,l)*comb(h-a,b-l)/comb(h,b)
    P=np.zeros(len(types))
    for k,((i,j),coeff,u)in cells(n,h,a,b,l).items():
     v=n*coeff*((n-1)*res.get(k,0.)+u)
     P+=v
     C[:,idx[a,i],idx[b,j]]+=p*v
     if a!=b:C[:,idx[b,j],idx[a,i]]+=p*v
    M[a,b,l]=P
 print('sym',n,h,abs(C-C.transpose((0,2,1))).max(),flush=True)
 bank=types,g,mu,C-np.outer(mu,mu),M
 pickle.dump(bank,q.open('wb'))
 return bank
def display(n,h):
 types,g,mu,C,M=compute(n,h)
 v=np.array([[int(k==a)for k,j in g]for a in range(3,h//2+1,3)])
 t=(n-h)//3
 for i in (types.index(((n+1)//2,)),next(k for k,z in enumerate(types)if z[0]==3 and max(z)<=3),0):
  a=v@mu;U=v@C[i]@v.T;b=mu[:t];cross=v@C[i,:,:t]
  y=np.vstack((np.r_[1,b],np.column_stack((b,C[i,:t,:t]+np.outer(b,b)))))
  m=np.column_stack((a,cross+np.outer(a,b)))
  mat=U+np.outer(a,a)-m@np.linalg.solve(y,m.T)
  opt=np.linalg.solve(y,m.T)
  print(n,h,types[i],'mu',np.round(a,5),'var',np.round(np.diag(U),6),'Schur',np.round(np.diag(mat),6),'orient',np.round(opt[0],5),flush=True)
if __name__=='__main__':
 for h in sys.argv[1:]:display(45,int(h))

