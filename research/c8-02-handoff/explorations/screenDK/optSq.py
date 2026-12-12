import numpy as np, networkx as nx
from scipy.optimize import minimize
rng=np.random.default_rng(914971)
def optimize(g,R,power):
 n=len(g)
 K=nx.to_numpy_array(g)+np.eye(n)
 C=[[]]+list(nx.enumerate_all_cliques(nx.complement(g)))
 U=np.zeros((len(C),n))
 for i,c in enumerate(C):U[i,c]=1
 H=(U@K==0).astype(float)
 def fun(y):
  x=np.exp(y[:n]); q=1/(1+K@x)
  p=np.exp(U@y[:n]);p/=p.sum()
  a=p@H
  if power:
   A=a**power; Q=q**power
   S=x@A; T=x@Q
   da=power*x*a**(power-1)/S;dq=-power*x*q**(power-1)/T
   dw=x*(A/S-Q/T)
   f=np.log(S/T)
  else:
   t=np.exp(y[-1])
   A=(a-t).clip(0);Q=(q-t).clip(0)
   da=x*(a>t);dq=-x*(q>t)
   dw=x*(A-Q);f=dw.sum()
  dw+=((H@da-a@da)*p)@U-x*(K@(dq*q*q))
  dw=np.append(dw,-t*(da+dq).sum() if not power else 0.)
  return f,dw
 for i in range(R):
  y=rng.normal(0,2.8,n+1)
  y[-1]=-rng.uniform(.3,5.)
  opt=minimize(fun,y,jac=True,method='L-BFGS-B',bounds=[(-9,9)]*n+[(-12,0)],options={'maxiter':95,'ftol':1e-13,'gtol':1e-11})
  if opt.fun<-1e-7:
   print('negative',n,power,list(g.edges()),opt.fun,opt.x,flush=True);return 1
 return 0
for power in [2,0,5]:
 for j in range(850):
  n=int(rng.integers(5,15))
  if j%4==0:g=nx.complete_multipartite_graph(*[int(k) for k in rng.multinomial(n,np.full(4,1/4)) if k>0])
  elif j%4==1:
   g=nx.path_graph(n)
   for _ in range(n//2):g.add_edge(*map(int,rng.choice(range(n),size=2,replace=False)))
  elif j%4==2:
   g=nx.complement(nx.complete_multipartite_graph(*[int(k) for k in rng.multinomial(n,np.full(3,1/3)) if k>0]))
   for _ in range(n//3):g.add_edge(*map(int,rng.choice(range(n),size=2,replace=False)))
  else:
   g=nx.gnp_random_graph(n,rng.uniform(.2,.88),seed=int(rng.integers(1,10**8)))
  if nx.is_connected(g) and optimize(g,2,power):break
 else:print('no negative',power,flush=True)
