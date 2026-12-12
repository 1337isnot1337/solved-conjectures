import cvxpy as cp, numpy as np,itertools,sys
from functools import lru_cache
def run(span,per=0,symm=False):
 base=list(range(span))
 if per and span>per:base=list(range(per))
 @lru_cache(None)
 def key(u):
  u=tuple(sorted(u));s=u[0];u=tuple(i-s for i in u)
  if any(u):
   if per:
    seen=set()
    while u not in seen:
     seen.add(u)
     u=tuple(sorted(i*2%per for i in u))
    return min(tuple(sorted((i-j)%per for i in v)) for v in seen for j in v)
   while not any(i%2 for i in u):u=tuple(i//2 for i in u)
   if symm:u=min(u,tuple(u[-1]-i for i in reversed(u)))
  return u
 rows=list(itertools.combinations_with_replacement(base,2))
 I={}
 def ix(u):
  k=key(u)
  if k not in I:I[k]=len(I)
  return I[k]
 mat=np.array([[ix(a+b) for b in rows] for a in rows])
 X=cp.Variable(len(I))
 e=np.array([int(i==j) for i,j in rows])
 M=X[mat]-np.outer(e,e)
 con=[M>>0,X[ix((0,0,0,0))]==2]
 p=cp.Problem(cp.Minimize(X[ix((0,0,0,1))]),con)
 p.solve(solver='CLARABEL',tol_gap_abs=1e-8,tol_feas=1e-8)
 print('span',span,'per',per,'vars',len(I),len(e),p.status,round(p.value,8),'reverse',round(X.value[ix((0,1,1,1))],5),'squares',round(X.value[ix((0,0,1,1))],5),flush=True)
 if span<=4:print(list(zip(I,np.round(X.value,5))))
 np.savez(f'sol-{span}-{per}-{int(symm)}',G=con[0].dual_value,D=mat,e=e,x=X.value,keys=list(I))
if __name__=='__main__':
 for u in sys.argv[1:]:run(*map(int,u.split(':')))
