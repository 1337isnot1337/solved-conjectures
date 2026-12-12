from newt import *
from peel6 import peel
import scipy.sparse.linalg as sla
import secure, sys
def project(I):
 t=time();sel=np.zeros(sz,dtype=bool);sel[np.unique(X[I])]=True
 cols=np.flatnonzero(np.repeat(sel,30))
 L=mat(I)
 E,p=mapr()
 T=(L-(L@p)@p.T/6.)@E
 Q=sp.csr_matrix((np.ones(len(H)),(H,np.arange(len(H)))),shape=(len(H),len(H)))
 A=(T@Q).tocsr(); A.eliminate_zeros(); A=A[:,cols].tocsr()
 A=sp.diags(1/np.sqrt(A.power(2).sum(1).A1))@A
 J=(A@A.T).tocsc()
 op=sla.splu(J+sp.eye(len(I),format='csc')*1.e-9,permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.,options={'SymmetricMode':True})
 print('projection',round(time()-t,1),A.shape,A.nnz,J.nnz,op.nnz,flush=True)
 def pr(v,steps=1):
  u=proj(v)
  w=u[cols]
  for _ in range(steps):w-=A.T@op.solve(A@w)
  u[cols]=w
  return u
 return pr,cols
if __name__=='__main__':
 tag=sys.argv[1]; start=sys.argv[2];cut=float(sys.argv[3]);it=int(sys.argv[4]);goal=float(sys.argv[5])
 s=np.fromfile(start+'.scores');j,d=peel(s<cut,True,False)
 if len(sys.argv)>6:j=np.load(sys.argv[6])
 print('face',len(j),sum(~Z[j]),len(d),'mono',0 in j,flush=True)
 if len(j)>16000:exit(1)
 np.save(tag+'.z',j)
 secure.Z=np.zeros(len(Z),dtype=bool);secure.Z[j]=True
 secure.pr,secure.p0=project(j)
 x=secure.pr(np.fromfile(start+'.dat'),4);x.tofile(tag+'.prep');print('initial zeros',np.max(abs(score(x)[j])),flush=True)
 secure.solver(file=tag+'.prep',tag=tag,wt=goal,dt=goal,n=it)
