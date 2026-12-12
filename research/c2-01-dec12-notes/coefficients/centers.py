from math import comb
from fractions import Fraction as F
from functools import lru_cache
def add(*p):
 out={}
 for f in p:
  for i,v in f.items():out[i]=out.get(i,0)+v
 return {k:v for k,v in out.items() if v}
def sc(a,p):return {k:a*v for k,v in p.items() if a*v}
one={():F(1)}
def mul(*pp):
 v=one
 for p in pp:
  w={}
  for i,x in v.items():
   for j,y in p.items():
    ij=tuple(sorted(i+j))
    w[ij]=w.get(ij,0)+x*y
  v=w
 return v
def x(i):return {(1,)*i:F(1),**{(1,)*(i-j)+(j,):F(i+1-j,i+1) for j in range(2,i+1)}}
def A(i):return sc(i,x(i-1))
def power(t,n):
 out=[one]
 for j in range(1,n+1):
  out.append(add(*(sc(((t+1)*i-j)*F(1,j), mul(A(i+1),out[j-i]))for i in range(1,j+1))))
 return out
@lru_cache(None)
def parts(n,a=1):
 if n==0:return ((),)
 return tuple((i,)+v for i in range(a,n+1) for v in parts(n-i,i))
def output(n):
 y=add(mul(A(2),add(*(mul(A(j),A(n-j))for j in range(1,n)))),sc(-1,A(n)))
 return sc(1/y[(1,)*(n-1)],y)
@lru_cache(None)
def grun(D,odd):
 u=power(F(-1,2) if odd else F(-1),D)
 # ordinary log(zw(1/f(w)-1/f(z))/(z-w))=log(1-sum u_{i+j}z^i w^j)
 base={}
 for i in range(1,2*D+1):
  for j in range(1,2*D+1-i):
   h=i+j
   if (not odd and h<=D) or (odd and h%2==0):
    base[i,j]=u[h//(1+odd)]
 b={};p={(0,0):one}
 for k in range(1,D+1):
  q={}
  for (i,j),a in base.items():
   for (l,m),c in p.items():
    if i+j+l+m>(1+odd)*D:continue
    key=(i+l,j+m)
    q[key]=add(q.get(key,{}),mul(a,c))
  for idx,val in q.items():b[idx]=add(b.get(idx,{}),sc(F(1,k),val))
  p=q
 return b
def blocks(D,extras=''):
 # Matrix quadratic multipliers, lists of (sign,degree,polynomials), each list placed in matrix in order
 for odd in (0,1):
  if odd and 'o' not in extras:continue
  B=grun(D,odd)
  J=lambda i: 2*i-1 if odd else i
  for s in range(1,D+odd):
   K=D-s+odd
   for kmax in (range(1,min(s,K)+1) if 'm' in extras else [min(s,K)]):
    I=min(s,kmax)
    kmax=K if kmax==min(s,K) else kmax
    if I==1 and '1' not in extras and K==1:continue
    ms=[(i,{q:F(1)})for i in range(1,I+1) for q in parts(s-i)]
    terms=[(F(1,J(i)),s-i,[p if h==i else {} for h,p in ms])for i in range(1,I+1)]
    for k in range(1,kmax+1):
     terms.append((-J(k),s+k-odd,[mul(p,B[J(i),J(k)]) for i,p in ms]))
    yield ('g',odd,s,kmax),terms
 for i in range(1,D+1):
  for s in range(D-i+1):
   ms=[{q:F(1)}for q in parts(s)]
   pairs=[('b',[(F(1),x(i),i)])]
   if 'a' in extras:
    G=power(-1-i,i)[i]
    pairs.append(('inv',[(F(1),sc(1/G[(1,)*i],G),i)]))
   if 'c' in extras and i>1:
    C=power(F(1,2),i)
    pairs.append(('rob',[(F(1,i),C[j],j) for j in range(1,i+1)]))
   for name,seq in pairs:
    yield (name,i,s),[(1,s,ms)]+[(-coeff,s+j,[mul(p,h) for p in ms]) for coeff,h,j in seq]
def solve(n,D,extra='',save=''):
 import numpy as np,cvxpy as cp
 B=[parts(i) for i in range(D+1)]
 def mat(i,v):return np.array([[float(p.get(t,0)) for p in v] for t in B[i]])
 residual=[np.zeros((len(b),len(b))) for b in B]
 residual[0][0,0]=1
 v=mat(n-1,[output(n)])
 residual[n-1]-=v@v.T
 constraints=[]
 eps=cp.Variable()
 variables={}
 for name,terms in blocks(D,extra):
  j=len(terms[0][2])
  q=cp.Variable((j,j),symmetric=True)
  constraints.append(q>>eps*np.eye(j))
  variables[name]=q
  for k,i,ps in terms:
   m=mat(i,ps)
   residual[i]=residual[i]-float(k)*m@q@m.T
 for i,r in enumerate(residual):
  h=len(B[i])
  if h>1:constraints.append(r[1:,1:]>>eps*np.eye(h-1))
  v=r[:,0]
  constraints.append(v==0) if i else None
 p=cp.Problem(cp.Maximize(eps),constraints)
 print('solving',n,D,extra,len(variables),sum(x.size for x in variables.values()),flush=True)
 try:p.solve(solver='CLARABEL',max_iter=100)
 except Exception as e:print(e,flush=True);return
 print(p.status,p.value,flush=True)
 if save and p.value and p.value>1e-10:
  import pickle
  pickle.dump((n,D,extra,{name:q.value for name,q in variables.items()}),open(save,'wb'))
 return p.value
if __name__=='__main__':
 import sys
 for n in map(int,sys.argv[2:]):
  solve(n,n-1,sys.argv[1],f'd{n}.pkl')
