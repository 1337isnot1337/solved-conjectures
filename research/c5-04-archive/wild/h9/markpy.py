from covh import *
from nocat import trans
from math import comb
from functools import cache
import numpy as np,pickle,subprocess
from pathlib import Path
@cache
def data(n,typ):
 nm='marked%d_'%n+'_'.join(map(str,typ))+'.dat'
 if not Path(nm).exists():
  if n==39 and typ==(4,)+(2,)*8:nm='mdp39.dat'
  else:
   with open(nm,'w')as out:subprocess.run(['./mdp',*map(str,typ)],check=True,stdout=out)
 d=defaultdict(list)
 for line in open(nm):
  a,b,l,i,j,N,x,y,z,e=map(int,line.split())
  d[a,b,l].append((i,j,N,x,y,z,e))
 tp,R=kernels(n)
 k=tp.index(typ)
 assert all(sum(p[2] for p in d[key])==v[k]for key,v in R.items()),(n,typ)
 return d
@cache
def xmark(n,h,typ,a,b,l):
 # Returns W_a U_b, W_a W_b without sorting sizes
 t=(n-h)//3;d=data(n,typ)
 residual=(l,a-l,b-l,h-a-b+l)
 M=np.zeros((2,t+1,t+1))
 for key,((q,r),coeff,u) in cells(n,h,a,b,l).items():
  s,f,i=key
  v=(i,s-i,f-i,n-s-f+i)
  L=[(w-y)//3 for w,y in zip(v,residual)]
  x=[g/comb(w,3) if g else 0. for g,w in zip(L,v)]
  y=[p*(g-1)/comb(w-3,3) if g>1 else 0. for g,w,p in zip(L,v,x)]
  same=0.
  if u:
   j=next(j for j,w in enumerate(v)if w%2)
   same=(v[j]//2)*x[j]*u
  m=l0=0.
  for i,j,s,wa,wb,dis,eq in d[key]:
   m+=x[i]*wa
   l0+=(x[i]*x[j] if i!=j else y[i])*dis+x[i]*eq
  M[0,q,r]+=n*coeff*(same+(n-1)*m)
  M[1,q,r]+=n*coeff*(same+(n-1)*l0)
 return M
@cache
def joint(n,h,typ,a,b):
 return np.tensordot(trans(h,a,b)[1],np.array([xmark(n,h,typ,a,b,l)for l in range(min(a,b)+1)]),axes=1)
def meanw(n,h,a):
 t=(n-h)//3
 def rate(j):
  s=a+3*j
  r,k=(s,j)if s%2 else(n-s,t-j)
  return n*comb(t,j)*comb(n//2,s//2)/comb(n,s)*(r//2)*k/comb(r,3) if k else 0.
 return np.array([rate(j)for j in range(t+1)])
def schur(K,T,W):
 v,Q=np.linalg.eigh(W)
 if v.min(initial=0)<-1e-8:print('eigen WARN',v.min(),W.shape,flush=True)
 Q=Q[:,v>1e-12]/np.sqrt(v[v>1e-12])
 T=T@Q
 return K-T@T.T
def adjust(n,h,typ,raw,r,K,common,ver=False):
 if r>3:return K
 if r==0:
  g,mu,C,M=common(n,h,typ)
  t=(n-h)//3
  C=C[:t,:t]+np.outer(mu[:t],mu[:t])
  cross=joint(n,h,typ,3,0)[0,0][:,1:]
  cr=[]
  for a,p in raw:
   if a==0:cr.append(mu[:t]);continue
   w=[i for i,(b,j)in enumerate(g)if a==b and(p=='U'or not j)]
   cor=common(n,h,typ)[2]
   cr.append(cor[w,:t].sum(axis=0)+mu[w].sum()*mu[:t])
  V=np.array(cr)
 W=joint(n,h,typ,3,3)[r,1]
 Q=np.array([meanw(n,h,3)if a==0 else (joint(n,h,typ,3,a)[r,0].sum(axis=1)if p=='U' else joint(n,h,typ,3,a)[r,0][:,0])for a,p in raw])
 if r==0:
  Z=cross@np.linalg.inv(C)
  W=W-Z@cross.T
  Q=Q-V@Z.T
 A=schur(K,Q,W)
 if ver:
  print(h,r,'in',np.round(np.diag(K),7),'out',np.round(np.diag(A),7),'ratio',np.round(np.diag(A)/np.diag(K),5),'min',np.linalg.eigvalsh(A).min(),flush=True)
 if np.min(np.linalg.eigvalsh(A))<-1e-8:raise ValueError((h,r,K,A))
 return A

