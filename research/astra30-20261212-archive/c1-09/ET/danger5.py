from sdp5 import *
from itertools import combinations
def bad(G):
 n=len(G)
 for i in range(n):
  for j,k in combinations([z for z in range(n) if z!=i],2):
   a,b,c=G[i][j],G[i][k],G[j][k]
   if a==b and (a==c+3 or (a!=c and max(a,c)<3)):return True
 return False
Z=np.fromfile('O5.dat',dtype=np.uint8).reshape(-1,10);Y=np.fromfile('danger.npy',offset=128,dtype=np.int64)
q=Y==0
A=sp.load_npz('five_A.npz').tocsr()
F=sp.load_npz('flags.npz')
T=np.load('shapes.npy')
h=np.repeat([i in {1,6} for i in range(11)],T*T)
L=(A[:,~q].getnnz(axis=1)==0)
E=A[L][:,q].astype(float).tocsr()
M=F[h][:,q].astype(float).tocsr()
print(E.shape,M.shape,flush=True)
def blocks2(a):
 yield a[:108*108].reshape(108,108)
 yield a[108*108:].reshape(78,78)
def projected(a):
 z=[]
 for H in blocks2(a):
  e,v=la.eigh(H,check_finite=False,driver='evd')
  v=v[:,e<0];z.append(((v*e[e<0])@v.T).ravel())
 return np.concatenate(z)
if __name__=='__main__':
 r=linprog(np.ones(E.shape[1]),A_eq=E,b_eq=np.zeros(E.shape[0]),bounds=(1,None),method='highs-ipm',options={'threads':1,'time_limit':800,'disp':True,'run_crossover':'off'})
 print('lp',r.success,r.fun,r.message,flush=True)
 if r.success:np.save('dangerLP5',r.x)
