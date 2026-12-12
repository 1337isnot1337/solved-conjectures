import plainfast as b
import numpy as np, itertools as it
import pickle
from pathlib import Path
def generate():
 sel=np.nonzero(b.E(0,1))[0]
 g=b.G[sel];cl=b.c[sel]
 def E(i,j):return b.E(i,j,g)
 def fact(t,start):
  a,j,n=[(0,0,0),(0,1,3),(0,1,4),(0,0,4),(1,1,4)][t]
  if n==0:return 1,start
  x=[a,*range(start,start+n-1),j]
  v=E(*x[:2])
  for y,z in zip(x[1:],x[2:]):v*=E(y,z)
  return v,start+n-1
 T=np.zeros((5,5,b.D))
 for i,j in it.combinations_with_replacement(range(5),2):
  f,k=fact(i,2);h,t=fact(j,k)
  v=np.ones_like(g)*f*h
  T[i,j]=T[j,i]=np.bincount(cl,weights=v,minlength=b.D)/b.w
 np.save('mgram.npy',T)
 return T
T=np.load('mgram.npy') if Path('mgram.npy').exists() else generate()
def basic(p,a=.1):
 return np.array([[1,0,0,0,0],[(1-a)**2,-(-2*a)/p**3,-1/p**4,0,0],[(a*a/p-(1-a)**2),0,0,1./p**4,0],[(a*a/p-(1-a)**2),0,0,0,1./p**4]])
def show(x):
 p=b.p@x
 t=T@x/p
 for a in [.0,.1,.2,.3,.4,.6]:
  f=basic(p,a)
  g=f@t@f.T
  cov=g-np.outer(g[:,0],g[:,0])
  std=np.sqrt(np.maximum(1e-28,np.diag(cov)))
  q=g[0,1]/g[0,2]
  ratio=std/g[0,2]
  rs=cov[1,2]/g[0,2]**2
  print(a,'q',round(q,5),'s',round(g[0,2],4),'dev',ratio[1:3].round(4),'cov',round(rs,5),'corr diag',round(cov[2,3]/std[2]**2,3),'pred',np.arcsin(q+q*(.75*ratio[2]**2+.25*cov[2,3]/g[0,2]**2)-rs)*2/np.pi)
if __name__=="__main__":
 import sys
 for f in sys.argv[1:]:show(np.load(f)[-410:])
