from rd1 import *
from itertools import product
from functools import cache
from math import comb
import cvxpy as cp

@cache
def can(p):
 k=len(p)
 return min(tuple(sorted(sum(((u>>j)&1)<<i for i,u in enumerate(z)) for j in range(15)))for z in permutations(p))
@cache
def lookup():return {can(tuple(v)):i for i,v in enumerate(P)}
def idx(p):return lookup()[can(tuple(sorted(set(p))))]
pairs=[(a,b)for a in range(4)for b in range(a,4)]
labels=np.array([bits[:,a]*bits[:,b]for a,b in pairs]).T
@cache
def matidx():
 def fields(S):return [S,7+S,56+S,32704^S]
 X=fields(448)
 arr=[]
 for l in range(4):
  Y=fields((64*((1<<l)-1))+(512*((1<<(3-l))-1)))
  arr.append(np.array([[idx((X[a],X[b],Y[j],Y[k]))for a,b in pairs]for j,k in pairs]))
 return np.stack(arr)
def mat9(x):
 R=np.zeros((10,10))
 for l,mat in enumerate(matidx()):
  R+=x[mat]*84*comb(3,l)*comb(6,3-l)
 return R
def test(v,mode):
 M=mat9(v)
 r=list(moments(v[N:]))
 k=0
 bases=[]
 for j,(a,b)in enumerate(pairs):
  if a!=b:bases.append(a+1)
 A=[]
 K=0.
 L0=0.
 for c,p,mu,L,U,W in r:
  if c[0]<c[1]:continue
  Z=cp.Variable((16,16),symmetric=True)
  V=Z-np.outer(mu,mu)
  w=p if c[0]==c[1]else 2*p
  A.extend([V>>0,V-L>>0,U-V>>0,Z@np.ones(16)==84*mu,Z>=0])
  # universal lower bound on pair overlaps forced by prior closure
  for f,t in [(bits[:,0]*bits[:,3],4*c[2]),(bits[:,1]*bits[:,3],c[1]),(bits[:,2]*bits[:,3],c[0])]:
   A.append(f@Z>=t*mu)
  for i in range(4):
   if i==0:
    A.extend([bits[:,i]@Z<=24*mu,bits[:,i]@Z>=max(0,24-6*c[2]-20)*mu])
   elif i<=2:A.append(bits[:,i]@Z<=24*mu)
  inv=[0,2,1,3]
  shr=labels[[sum(((x>>a)&1)<<b for a,b in enumerate(inv))for x in range(16)]]
  K=K+w*.5*(labels.T@Z@labels+shr.T@Z@shr)
  L0=L0+w*.5*(labels.T@np.outer(mu,mu)@labels+shr.T@np.outer(mu,mu)@shr)
 print('mean covariance',np.linalg.eigvalsh(M-L0)[:2],np.diag(M-L0).round(2),flush=True)
 if mode==1:A.extend([K-M<=1.e-5,K-M>=-1.e-5])
 obj=cp.Minimize(0 if mode==1 else cp.norm(K-M,'fro'))
 pr=cp.Problem(obj,A)
 pr.solve(solver='CLARABEL',max_threads=1,max_iter=75,verbose=False)
 print(pr.status,pr.value,flush=True)
if __name__=='__main__':test(np.load('shift0.035.npy'),int(sys.argv[1]))
