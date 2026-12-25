import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def lp(N, rho, kind):
 # raw degree scaled by Δ, s scaled by q
 X=np.linspace(0,1,N+1)
 S=np.linspace(0,1,N+1)
 x,s=np.meshgrid(X,S);x=x.flatten();s=s.flatten()
 m=x.size
 # types
 a,b=np.triu_indices(m)
 take=s[a]+s[b]>=1-1e-9
 a,b=a[take],b[take]
 if kind=='reduced':
  n=N+1
  idx=np.arange(m)//n
 else:
  n=m
  idx=np.arange(m)
 # variables p_i=phi_i /x, h_i=psi/x. max c
 row=[]
 col=[]
 val=[]
 bounds=[]
 def add(cols,vals,rhs):
  base=sum(len(z) for z in bounds)
  for j,v in zip(cols,vals):
   row.append(np.arange(len(rhs))+base);col.append(np.broadcast_to(j,rhs.shape));val.append(np.broadcast_to(v,rhs.shape))
  bounds.append(rhs)
 add([idx[a],idx[b],n+a,n+b,n+m], [x[a]*x[b]-s[a]*rho,x[a]*x[b]-s[b]*rho,1-x[a],1-x[b],(x[a]+x[b])*rho], (x[b]*s[a]+x[a]*s[b])*rho)
 a,b=np.triu_indices(m)
 add([idx[a],idx[b],n+a,n+b],[x[a]*x[b],x[a]*x[b],-x[a],-x[b]],np.zeros_like(a))
 A=coo_matrix((np.concatenate(val),(np.concatenate(row),np.concatenate(col)))).tocsr()
 objective=np.zeros(n+m+1);objective[-1]=-1
 r=linprog(objective,A,np.concatenate(bounds),bounds=[(None,None)]*n+[(0,None)]*(m+1),method='highs',options={'threads':1})
 print(N,rho,kind, -r.fun,flush=True)
 if n<m:
  print(np.round(r.x[:n],4))
 if n==m and N<=9:
  print(np.round(r.x[:n].reshape((N+1,N+1)),3))
 return r
if __name__=='__main__':
 for kind in ('reduced','all'):
  for N in (6,10,14):lp(N,47/106,kind)
