import itertools as it, cvxpy as cp,numpy as np, math, sys,functools
from fractions import Fraction as F
from math import factorial as fac,comb
def poch(a,n):
 return math.prod(a+k for k in range(n))
@functools.cache
def lag(n):
 return tuple((-1)**k*poch(k+F(1,2),n-k)/fac(n-k)/fac(k) for k in range(n+1))
@functools.cache
def pm(a,b):
 return tuple(F((1+(-1)**k)*sum(comb(a,i)*comb(b,k-i)*(-1)**(k-i) for i in range(k+1)),2**(a+b+1)) for k in range(0,a+b+1,2))
@functools.cache
def coeff(a,b,c,d):
 if a>b:return coeff(b,a,c,d)
 if c>d:return coeff(a,b,d,c)
 if (a,b)>(c,d):return coeff(c,d,a,b)
 t={}
 for i,j,k,l in it.product(*[range(n+1)for n in [a,b,c,d]]):
  z=lag(a)[i]*lag(b)[j]*lag(c)[k]*lag(d)[l]*fac(i+j+k+l)
  for u,g in enumerate(pm(i,j)):
   for v,h in enumerate(pm(k,l)):
    m=tuple(sorted((u,v)));t[m]=t.get(m,0)+z*g*h
 return {m:g for m,g in t.items() if g}
def solve(N,cut=0):
 # degrees <= N
 rows=[(i,d-i)for d in range(N+1)for i in range(d+1) if max(i,d-i)<=N-cut]
 pairs=[(i,j)for i,j in rows if i<=j]
 pos=[(i,j) for i in range(N+1) for j in range(i,N+1-i)]
 u=cp.Variable(len(pos))
 def get(f):return [float(f.get(m,0)) for m in pos]
 def mat(rows,mix):
  if mix: w=[float(poch(F(1,2),i)/fac(i))*(i==j) for i,j in rows]
  q=np.array([[get(coeff(i,l,j,k) if mix else coeff(i,j,k,l)) for k,l in rows] for i,j in rows])
  t=cp.reshape(q.reshape((-1,len(pos)))@u,(len(rows),)*2,order='C')
  if mix: t=t-p*np.outer(w,w)
  return t
 p=cp.Variable()
 con=[u[0]==1,mat(pairs,False)>>0,mat(rows,True)>>0]
 problem=cp.Problem(cp.Maximize(p),con)
 val=problem.solve(solver='CLARABEL',tol_gap_abs=2e-9,tol_feas=2e-9)
 print(N,cut,problem.status,val,1/val,dict(zip(pos,np.round(u.value,7))),flush=True)
 np.savez(f'opt{N}-{cut}.npz',u=u.value,b=con[1].dual_value,c=con[2].dual_value)
if __name__=='__main__':
 for n in sys.argv[1:]:solve(int(n))
