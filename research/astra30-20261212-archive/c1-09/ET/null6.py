from project6 import *
from scipy.optimize import linprog
q=np.load('core.npy')
x=(q[X]>0).all(axis=1)
print('rows',sum(x),sum(Z),sum(q))
L=mat(np.flatnonzero(x))
E,p=mapr()
T=(L-(L@p)@p.T/6.)@E
T=(T*36).tocsr();T.data=np.round(T.data,9);T.eliminate_zeros()
K=np.flatnonzero(np.bincount(T.indices,minlength=T.shape[1]))
A=T[:,K]
print('dim',A.shape,A.nnz,flush=True)
sp.save_npz('coreT.npz',A);np.save('coreK',K)
# x must satisfy A.T x=0. Normalize on complement of known support only
B=sp.vstack([A.T,(~Z[x]).astype(float)])
r=linprog(np.zeros(sum(x)),A_eq=B,b_eq=np.r_[np.zeros(A.shape[1]),1.],bounds=(0,None),method='highs-ds',options={'threads':1,'time_limit':1200,'disp':True,'presolve':True})
print('LP',r.success,r.message,flush=True)
if r.success:
 print('positive beyond',sum(r.x[~Z[x]]>1e-9),sum(r.x[Z[x]]>1e-9))
 np.save('core6sol',r.x)
