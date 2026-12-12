import numpy as np, networkx as nx
from scipy.optimize import minimize
rng=np.random.default_rng(20261212)
def optimize(g,R):
 n=len(g)
 a=nx.to_numpy_array(g)+np.eye(n)
 d={}
 for c in nx.enumerate_all_cliques(nx.complement(g)):
  if len(c)>6:break
  if len(c)>2:d.setdefault(len(c),[]).append(c)
 for k,C in d.items():
  indices=np.zeros((len(C),n))
  for i,c in enumerate(C):indices[i,c]=1
  inc=(indices@a>0)+0.
  def fun(y):
   w=np.exp(y[:-1])
   b=np.exp(y[-1])
   q=1/(b+a@w)
   p=np.exp(indices@y[:-1]);p/=p.sum()
   f=k-inc@(q*w)-b*(indices@q)
   av=p@f
   dq=(p@inc)*w*q**2+b*(p@indices)*q**2
   dw=p@((f-av)[:,None]*indices)/w - (p@inc)*q+a@dq
   db=dq.sum()-(p@indices)@q
   return av,np.append(w*dw,b*db)
  for i in range(R):
   y=rng.normal(0,1.2,n+1); y[-1]=rng.choice([-9.,-4.,0.])
   opt=minimize(fun,y,jac=True,method='L-BFGS-B',bounds=[(-8,8)]*n+[(-13,9)],options={'maxiter':75,'ftol':1e-13,'gtol':1e-11})
   if opt.fun<-1e-7:
    print(n,k,list(g.edges()),opt.fun,opt.x,flush=True);return 1
 return 0
if __name__=='__main__':
 for j in range(240):
  size=int(rng.integers(8,15));g=nx.gnp_random_graph(size,rng.uniform(.2,.84),seed=int(rng.integers(1,10**8)))
  if optimize(g,2):break
 else:print('no negative level found')
