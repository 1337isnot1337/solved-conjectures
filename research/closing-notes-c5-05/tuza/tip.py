from seed import *
from scipy.optimize import linprog
import numpy as np,json
from scipy.sparse import csr_matrix,coo_matrix
def lp(adj,n):
 T=np.array(list(ext(adj,n)));m=len(T)
 B=coo_matrix((np.ones(m*n),(np.arange(m).repeat(n),(np.arange(n)*6+T).ravel())),shape=(m,n*6)).tocsr()
 C=np.kron(np.ones((1,n)),np.eye(6))
 D=np.kron(np.eye(n),np.ones((1,6)))
 eq=np.vstack([C,D]); cost=np.zeros((n,6))
 for i in range(n):
  for j in range(n):
   if i!=j:cost[i,adj(i,j)]+=1
 res=linprog(-cost.ravel(),A_ub=-B,b_ub=np.zeros(m),A_eq=eq,b_eq=np.zeros(len(eq)),bounds=(-1,1),method='highs')
 print(n,m,res.status,-res.fun,flush=True)
 if -res.fun>0.01:print(np.round(res.x.reshape(n,6),3))
if __name__=='__main__':
 lp(wd,6)
 for g in json.load(open('samples.json')):
  lp(lambda i,j:g[i][j],12)
