from setup import *
import scipy.linalg as la
eq,ie,cls,n,sel=setup(True,2,1)
rows=[r for r in eq if max(r[0])<N]
M,d=mat(rows,n)
s=sel[sel<N];scale=np.array([.23077**A[i]*.104895**B[i]for i in s])
E=M[:,s].toarray()*scale[None,:]
E/=np.maximum(np.linalg.norm(E,axis=1,keepdims=True),1e-15)
print('rank start',E.shape,flush=True)
q,r,j=la.qr(E.T,mode='full',pivoting=True,check_finite=False)
k=(np.abs(np.diag(r))>1.e-9).sum()
print('rank',k,'degrees',len(s)-k,'time',time.process_time(),flush=True)
W=q[:,k:]*scale[:,None]
b=la.lstsq(M[:,s].toarray()*scale[None,:],d,cond=1.e-11)[0]*scale
print(b[:16],np.max(abs(M[:,s]@b-d)))
np.savez('red.npz',s=s,W=W,b=b,e=j[:k])
