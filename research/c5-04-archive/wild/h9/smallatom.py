from itertools import combinations_with_replacement, permutations, product
from collections import defaultdict
from math import prod,comb
import numpy as np
from functools import cache

def mini(x):
 return min(tuple(x[j^i] for j in u)for i in range(4)for u in ((0,1,2,3),(0,2,1,3)))

def scenarios(N):
 for a in range(1,N//2+1):yield (N-a,a)
 for x in product(range(N+1),repeat=3):
  v=x+(N-sum(x),)
  if min(v)<0 or min(v[0]+v[1],v[2]+v[3],v[0]+v[2],v[1]+v[3])<=0:continue
  if v==mini(v):yield v

def atoms(q):
 return [(0,'P')]+[(a,p)for p in ('U','B')for a in range(1,q//2+1)]+[(1,'E')]

def number(q,a,p):
 return comb(q,a)//(2 if a*2==q and p!='E' else 1)

def vec(q,v,w):
 # v full part counts, w restrictions
 y=np.zeros(2+2*(q//2))
 y[0]=1
 L=1 if len(v)==2 else 2
 for i in range(L):
  a=sum(t for k,t in enumerate(w) if k>>i&1)
  if a==0 or a==q:return
  b=sum(t for k,t in enumerate(v) if k>>i&1)
  siz=min(a,q-a)
  y[siz]+=1
  if i==0 or min(w[0]+w[3],w[1]+w[2])>0:y[q//2+siz]+=1
  y[-1]+=int(min(b,sum(v)-b)==1)
 return y

@cache
def small(N,q):
 fn='small_%d_%d.npy'%(N,q)
 from pathlib import Path
 if Path(fn).exists():return np.load(fn)
 sc=list(scenarios(N))
 n=len(atoms(q))
 d=np.zeros((n,n,len(sc)))
 for i,v in enumerate(sc):
  for w in product(*(range(1+min(q,x))for x in v)):
   if sum(w)!=q:continue
   y=vec(q,v,w)
   if y is None:continue
   prob=prod(comb(b,a)for a,b in zip(w,v))/comb(N,q)
   d[:,:,i]+=prob*np.outer(y,y)
 np.save(fn,d)
 return d

def sumgram(L):
 q=L.h//3
 keys=atoms(q)
 def entry(a,p,b,r):
  z=number(q,a,p)*number(q,b,r)
  if a*b:
   return z*sum(comb(a,l)*comb(q-a,b-l)*L.x(3*a,3*b,3*l,p,r)for l in range(min(a,b)+1))/comb(q,b)
  if a:return z*L.mean(3*a,p)
  if b:return z*L.mean(3*b,r)
  return L.p
 return np.array([[entry(*x,*y)for y in keys]for x in keys])

def tight_atoms(sy,levels,use2=True):
 top=max(levels);N=levels[top].n//3
 sc=list(scenarios(N))
 if not use2:sc=[s for s in sc if len(s)<4]
 wt=np.array([sy.var(('small',*v))for v in sc])
 sy.ge.extend(wt)
 sy.ge.append(sy.one-sum(wt))
 sy.small=wt
 sl=3 if use2 else 2
 keep=None;prev=None
 def constrain(Q,rows):
  for i,x in enumerate(rows):
   sx=np.tensordot(x,Q,axes=1)
   for z in rows[:i]:
    sy.ge.append(z@sx)
 for h,L in levels.items():
  q=h//3
  c=q//2
  if h>=24:break
  f=atoms(q)
  M=sumgram(L)
  M-=small(N,q)[:,:,:len(sc)]@wt
  sy.psd.append(((h,'tail'),M))
  e=np.eye(len(f));one=e[0]
  l=e[1:c+1].sum(axis=0)
  b=e[c+1:-1].sum(axis=0)
  v=e[-1]
  rows=[one,l-sl*one,b-one,v,l-v]
  for a in range(1,c+1):
   rows.extend((e[c+a],e[a]-e[c+a],number(q,a,'U')*one-e[c+a]))
  # When q=2, e[1] counts all labels.
  rows.append(e[1]-v)
  constrain(M,rows)
  for j in range(sl,sl+4):
   sy.ge.append((l-j*one)@np.tensordot(l-(j+1)*one,M,axes=1))
  R=np.array([one,l,v])
  Q=np.tensordot(R,np.tensordot(R,M,axes=1),axes=(1,1))
  if keep is not None:
   sy.psd.append(((h,'lost'),Q-keep))
   o,f,t=np.eye(3);constrain(Q-keep,[o,f-sl*o,t,f-t,3*q*o-t])
   sy.ge.append((f-(sl+1)*o)@np.tensordot(f-sl*o,Q-keep,axes=1))
  keep=Q

