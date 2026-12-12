from singles import np,tables,generate
from scipy.optimize import minimize
from functools import lru_cache
from itertools import combinations_with_replacement
import math
@lru_cache(None)
def tab(n,m):
    y=np.array([np.bincount(x,minlength=n) for x in combinations_with_replacement(range(n),m)])
    if m<1:return y,None
    d={tuple(c):j for j,c in enumerate(y)}
    v,_=tab(n,m-1)
    op=np.array([[d[tuple(c1+c)] for c1 in np.eye(n,dtype=int)] for c in v])
    return y,(v+1,op)
def deriv(p,a,m):
    n=len(a)
    y,(f,op)=tab(n,m)
    return np.sum(p[op]*f*a,axis=1)
def capacity(p,w):
    y,_=tab(len(w),int(np.round(w.sum())))
    mask=p>0.
    logc=np.log(p[mask])
    t=y[mask]-w[None,:]
    def fun(x):
       v=logc+t@x;g=v.max();r=np.exp(v-g)
       return np.log(r.sum())+g, (r@t)/r.sum()
    v=minimize(fun,np.zeros(len(w)),jac=True,method='BFGS',options={'gtol':1e-9})
    return v.fun+np.sum(w*np.log(w+1e-50))
def init(A):
    n=len(A)
    t=tables(n)[0]
    y,_=tab(n,n)
    p=np.ones(1)
    for h,a in zip(t,A): p=np.bincount(h,(p[:,None]*a).ravel())
    return np.all(y==1,axis=1).astype(float),p
def delta(p,h,a,w):
    m=int(np.round(w.sum()))
    x=deriv(p,a,m);y=deriv(h,a,m)
    b=np.maximum(w-a,0)
    v=capacity(x,b)-capacity(p,w)-(m-1)*math.log1p(-1/m)
    u=capacity(y,b)-capacity(h,w)-(m-1)*math.log1p(-1/m)
    return 2*v-u,x,y,v,u
def inspect(A):
    n=len(A)
    p,h=init(A)
    w=A.sum(0)
    l=set(range(n))
    fail=False
    while len(l)>1:
      kv=[(delta(p,h,A[i],w),i) for i in l]
      (z,x,y,v,u),i=max(kv,key=lambda t:t[0][0])
      if z<-1e-7 and not fail:
         fail=True
         print('GREEDY FAIL',sorted(l), [(round(t[0][3],5),round(t[0][4],5)) for t in kv], np.round(A,5),flush=True)
      l.remove(i);w=np.maximum(w-A[i],0)
      p=x;h=y
    return fail
if __name__=='__main__':
 for n in range(3,7):
  for k in range(30):
    A=generate(n)
    if inspect(A):break
  print(n,k,flush=True)
