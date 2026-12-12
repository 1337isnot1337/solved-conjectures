import numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla
import pickle,sys
from flint import fmpq
from math import lcm,gcd
from time import time
f=sys.argv[1];start=time()
h=np.fromfile(f+'.raw',np.int32);n,m,nz,s=h[:4]
r=5+n
T=sp.csr_matrix((h[r+nz:r+2*nz],h[r:r+nz],h[4:r]),shape=(n,m))
V=h[-m:];Y=np.fromfile(f+'.dat')
w=np.rint(Y[V]*10**8).astype(np.int64)
R=T@w
M=T.astype(float)
print('start',T.shape,T.nnz,flush=True)
A=M@M.T
d=np.sqrt(1/A.diagonal())
B=(sp.diags(d)@M).tocsr()
G=B@B.T
op=sla.splu(G.tocsc()+sp.eye(n,format='csc')*1.e-9,permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.,options={'SymmetricMode':True})
print('projector',round(time()-start,1),op.nnz,flush=True)
scale=10**8
w=w.astype(object)
for t in range(3):
 corr=np.zeros(m)
 for j in range(3):corr-=B.T@op.solve(d*(R+M@corr))
 step=10**5
 u=np.rint(corr*step).astype(np.int64)
 R=R*step+T@u
 w=w*step+u;scale*=step
 print('round',scale,'resid',max(abs(R)),max(abs(u)),flush=True)
np.save('refine-'+f,w)
P=pickle.load(open(f+'.fl','rb'))
z=[fmpq(i)for i in w]
for i,L in reversed(P):z[i]=sum((z[k]*fmpq(a,b) for k,a,b in L),fmpq(0))
d=lcm(*(int(b.q)for b in z))
print('back',max(abs(np.array([float(b/scale)for b in z])-Y[V])),'d',d,flush=True)
H=np.load('autmap.npy')
Z=np.fromfile('O5.dat',np.uint8).reshape(-1,10)
W=np.rint(Y.reshape(-1,6)*10**9).astype(np.int64)
W=(6*W-W.sum(1)[:,None]).ravel().astype(object)*(d*(scale//10**9))
W[V]=[int(b.p)*(d//int(b.q))*6 for b in z]
W=W[H]
assert not W.reshape(-1,6).sum(1).any()
g=gcd(*W);W=W//g
print('err',np.max(abs(Y-np.array(W,float)*(g/(scale*6*d)))),'max',np.max(abs(W)),'gcd',g,flush=True)
with open('wide-weights.txt','w')as out:
 for w,R in zip(Z,W.reshape(-1,30)):print(''.join(map(str,w)),*R,file=out)
