from hbound import *
from boxtest import *
import os, sys, json
bstart=((N,14*N//10,MIN_H,MIN_H),(7*N,42*N//10,N//10,72*N//1000))
scale=np.array([1.,1.,.024,.005])*N
def make(bounds):
 keys='r0 r1 m0 m1 L0 L1 k0 k1 T0 T1 cl cu alo ahi p0 p1 e0 ut d ab1'.split()
 z=dict(zip(keys,[p/N for p in bounds]));z['box']=None
 return z
def split(B,d):
 a,b=B
 m=(a[d]+b[d])//2
 return (a,(*b[:d],m,*b[d+1:])),((*a[:d],m,*a[d+1:]),b)
def dims(B):
 a,b=B;return (np.array(b)-a)/scale
def base(B=bstart,tol=.1):
 c=contract(B)
 if not c:return
 b,pp=c
 v=dims(b); j=int(np.argmax(v))
 if v[j]<=tol:
  yield b,pp;return
 for son in split(b,j):yield from base(son,tol)
def probe(tol=.13):
 t0=tm();bs=[]
 for b,p in base(tol=tol):
  bs.append(b)
  if len(bs)>180000:break
 print('boxes',len(bs),round(tm()-t0,3),flush=True)
 print('bounds',np.array(bs)[:,0].min(0)/N,np.array(bs)[:,1].max(0)/N,flush=True)
def checkz():
 for z in test+np.loadtxt('surv0-qdpncmbsaevu.txt').tolist():
  box=bb(z,[.000001,.000001,1e-7,1e-7]);b=tuple(tuple(int(t*N)for t in v)for v in box)
  c=contract(b)
  print(z,'out' if not c else np.round(np.array(c[1][10:14])/N,6),flush=True)
if __name__=='__main__':
 checkz();probe(.2);probe(.1);probe(.06)
