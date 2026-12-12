import plainfast as pl
import numpy as np, itertools as it
from pathlib import Path
D=pl.D;G=pl.G
edge=lambda i,j: pl.E(i,j,G)
def moments():
 z=edge(0,1)*(1-edge(0,2))*(1-edge(1,2))
 out={}
 for ispair in (False,True):
  a=3+ispair
  sel=np.nonzero(z*((1-edge(0,3))*(1-edge(1,3))*edge(2,3) if ispair else 1))[0]
  g=G[sel];c=pl.c[sel]
  print("sel",ispair,len(sel))
  def mono(i,t):
   z=pl.E(2+t//2,i,g)
   if t==4:return z
   return z*(pl.E(0,i,g)+(1-2*(t%2))*pl.E(1,i,g))
  # δ at t=1,3. sum at 0,2. d_z at 4.
  l={0:mono(3,0)} if False else {i:[mono(i,j) for j in range(4 if ispair else 2)] for i in range(a,8)}
  for k in range(9-a):
   for key in it.combinations_with_replacement(range(4 if ispair else 2),k):
    v=np.ones(len(g),dtype=np.int32)
    for i,t in enumerate(key):v*=l[i+a][t]
    out[ispair,key]=np.bincount(c,weights=v,minlength=D)/pl.w
 import pickle
 with open('xy23data','wb') as f:pickle.dump(out,f)
 return out
def show(x):
 import pickle
 out=pickle.load(open('xy23data','rb')) if Path('xy23data').exists() else moments()
 t=lambda k:float(out[k]@x)
 p=pl.p@x
 for i in (False,True):
  y=t((i,())); print(i,'mass',y/p)
  for j,k in out:
   if i==j and sum(k)%2==0:
    print(''.join('sdtv'[a] for a in k),round(t((i,k))/y*10**len(k),7),end=' ')
  print()
 print('gains best 4th',((t((False,(1,1)))**3/t((False,(1,)*4)))**.5)/p,
 'd2',t((False,(1,1)))/p,'d4',t((False,(1,)*4))/p,
 'corr',t((True,(1,3)))/t((True,(1,1))))
if __name__=='__main__':show(np.load('wide29.npy')[-D:])

