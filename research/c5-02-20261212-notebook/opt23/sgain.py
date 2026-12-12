from base import *
from scipy.linalg import eigvalsh
def h(i,j):
 return E(i,j)-2*M(i,j)
def factors(i,j):
 return (h(i,j),M(i,j),E(i,j)-.16,.5-E(i,j))
def tests(mm=.08,p=.29):
 # root x/y slack, multiplied by signed monomials and squares
 for r in (1,2):
  for key,I in rooted(r):
   tags=[];ls=[]
   for i in range(r):
    for j in range(i,r):
     for a,u in enumerate(factors(i,4)):
      for b,v in enumerate(factors(j,5)):
       tags.append((r,key,'pairs',i,j,a,b))
       ls.append(u*v)
   # root-specific specified sets for the end cut
   u=flags(range(r),[4],I)
   v=flags(range(r),[5],I)
   C=np.unique(u)
   for msk in range(1,1<<(len(C)-1)):
    A=(msk>>np.searchsorted(C,u))&1
    B=(msk>>np.searchsorted(C,v))&1
    vec=np.zeros(len(G));vec[I]=A*(1-B)*h(4,5)[I]
    tags.append((r,key,'flip',msk))
    ls.append(vec)
   for desc,(n,vals,T) in zip(tags,gram(r,1,I,ls)):
    yield desc,n,vals,T

def residual(FILE):
 x=np.load(FILE)
 hyp=lin(h(0,1))
 R=lambda f:lin(f)@x
 p=R(E(0,1))
 print('p',p,'gain',hyp@x)
 v=np.array([R(np.prod([h(0,j) for j in range(1,i+1)],axis=0)) if i else 1 for i in range(6)])
 BB=np.array([[(1-h(0,1))*0]]) if False else None
 print('norm. moments',v/p**np.arange(6))
 for tag,e in [('mono',M(0,1)),('cross',E(0,1)-M(0,1)),('both',h(0,1)),('none',1.-E(0,1))]:
  H=np.zeros((3,3))
  for i,j in it.product(range(3),repeat=2):
   H[i,j]=R(e*np.prod([h(0,k) for k in range(2,2+i)],axis=0)*np.prod([h(1,k) for k in range(4,4+j)],axis=0))/p**(i+j)
  print(tag,H.round(6))
 # U flips by phi, psi quadratic in h on each sign. averaging vertex sign reflection
 y=np.linspace(0,1,81)
 F=np.vstack([np.ones_like(y),y,y*y])
 A=np.stack([np.array([i,j,k]) for i in range(-8,10) for j in range(-40,41) for k in range(-14,21)])
 t=A@F
 phi=(A-np.min(t,axis=1)[:,None]*np.array([1.,0,0]))/np.maximum(1,np.ptp(t,axis=1))[:,None]
 phi=np.unique(phi.round(5),axis=0)
 print('phi',len(phi))
 t=phi@(v[1:4]/p**np.arange(3))
 def make(e):
  return np.array([[R(e*np.prod([h(0,k) for k in range(2,2+i)],axis=0)*np.prod([h(1,k) for k in range(4,4+j)],axis=0))/p**(i+j) for j in range(3)]for i in range(3)])
 A,B=make(M(0,1)),make(E(0,1)-M(0,1))
 a=t+np.sum(phi*(phi@A),axis=1)
 V=a[:,None]+a[None,:]-2*(phi@B@phi.T)
 i,j=np.unravel_index(V.argmin(),V.shape)
 print('low-field',V[i,j],phi[i],phi[j])
def stats(x):
 bad=[]
 for tag,n,u,A in tests():
  y=(A@x).reshape(n,n)
  v=eigvalsh(y)[0]
  if v<-1.e-12:bad.append((v,tag))
 print(len(bad),sorted(bad)[:12])
if __name__=='__main__':
 import sys
 for file in sys.argv[1:]:
  residual(file)
  stats(np.load(file))
