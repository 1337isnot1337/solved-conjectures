import numpy as np, networkx as nx
from scipy.optimize import minimize
rng=np.random.default_rng(914971)
def optimize(g,R,power):
 n=len(g)
 K=nx.to_numpy_array(g)+np.eye(n)
 C={}
 for c in nx.enumerate_all_cliques(nx.complement(g)):
  if len(c)>7:break
  C.setdefault(len(c),[]).append(c)
 for k,cc in C.items():
  if k<2 or k+1 not in C:continue
  U=np.zeros((len(cc),n))
  for i,c in enumerate(cc):U[i,c]=1
  H=(U@K==0).astype(float)
  def fun(y):
   x=np.exp(y);q=1/(K@x)
   p=np.exp(U@y);p/=p.sum()
   f=H@x;w=H@(x*q)
   a=(1-H)*x; b=H*(x*q)
   d=((a@K)*b).sum(1)
   t=(f-p@f)*(w-p@w)+d; av=p@t
   h=(p*(f-p@f))@H+(p@(H*(a@K)))
   grad=(((t-av)*p)@U+x*((p*(w-p@w))@H+h*q-K@(h*x*q*q)+p@((1-H)*(b@K))))
   den=p@f
   if den<1e-15:return 0.,np.zeros_like(x)
   return av/den,(grad-(av/den)*(((f-den)*p)@U+x*(p@H)))/den
  for i in range(R):
   y=rng.normal(0,1.4,n)
   opt=minimize(fun,y,jac=True,method='L-BFGS-B',bounds=[(-6,6)]*n,options={'maxiter':65,'ftol':1e-13,'gtol':1e-11})
   if opt.fun<-1e-7:
    print('negative',n,k,list(g.edges()),opt.fun,opt.x,flush=True);return 1
 return 0
for j in range(200):
 n=int(rng.integers(6,14))
 g=nx.gnp_random_graph(n,rng.uniform(.2,.88),seed=int(rng.integers(1,10**8)))
 if optimize(g,1,0):break
else:print('no negative',flush=True)
