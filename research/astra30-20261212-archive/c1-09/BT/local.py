from minfam import *
from fam import Q
from fractions import Fraction as Qr
from math import lcm,gcd
import sys
def matrix(F):
 a,b,c=np.indices((6,6,6)).reshape(3,-1)
 j=np.flatnonzero(good(F,a,b,c)&(a<=b))
 a,b,c=a[j],b[j],c[j];n=len(a)
 P=np.stack([a*6+b,b*6+a,a*6+c+36,b*6+c+36])
 B=sp.csc_matrix((np.ones(4*n),P.T.ravel(),4*np.arange(n+1)),shape=(72,n)).toarray().astype(int)
 return B,np.stack([a,b,c],axis=1)
diag=np.tile(np.eye(6,dtype=int).ravel(),2)
ones=np.ones(72,dtype=int)
def integral(v):
 v=[Qr(x).limit_denominator(10000)for x in v]
 q=lcm(*(x.denominator for x in v))
 a=np.array([int(x*q)for x in v])
 return a//gcd(*a)
def find(F):
 B,_=matrix(F)
 M=np.vstack([B.T,-ones,diag])
 a=linprog(np.ones(144),A_ub=np.hstack([-M,M]),b_ub=-np.eye(1,len(M),len(M)-1)[0],method='highs-ds',options={'threads':1})
 if not a.success:raise ValueError(F)
 v=integral(a.x[:72]-a.x[72:])
 assert min(B.T@v)>=0 and v@ones<=0 and v@diag>=1
 return v
def primal(F,d=10):
 B,U=matrix(F)
 res=linprog(np.arange(B.shape[1]),A_eq=B,b_eq=d*ones-diag,method='highs-ds',options={'threads':1})
 if not res.success:return None
 z=integral(np.append(res.x,1.))
 assert np.array_equal(B@z[:-1],z[-1]*(d*ones-diag))
 return z
if __name__=='__main__':
 feasible=set(tuple(map(int,r.split()))for r in open('feasible.txt'))
 allF=set()
 for k,(F,orb)in enumerate(suborbits()):
  allF|=orb
 print('ntot',len(allF))
 cert=[]
 for F,orb in suborbits():
  if F not in feasible and not any(Fp not in feasible and Fp in allF for x in Q if x not in F and (x^63)not in F for Fp in [tuple(sorted(F+(x,)))]):
   v=find(F)
   print('out',len(F),len(orb),*(digits(x) for x in F),sum(v!=0),'max',max(abs(v)),v@ones,v@diag)
   cert.append((F,v))
  if F in feasible and not any(tuple(x for x in F if x!=t)in feasible for t in F):
   z=primal(F,20);print('in',*map(digits,F),'size',sum(z!=0),'den',z[-1])
 with open('local-certs.txt','w')as f:
  for F,v in cert:print(' '.join(map(digits,F)),':',' '.join(str(i)+'='+str(t)for i,t in enumerate(v)if t),file=f)
 print(len(cert))
