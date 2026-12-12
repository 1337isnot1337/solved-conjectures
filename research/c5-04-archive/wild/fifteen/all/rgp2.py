from bounds import *
from scipy import sparse
import cvxpy as cp
C0=[c for c in allc if c[0]>=c[1]]
def ingredients():
 P=clsdata()
 P=P.astype(np.int32)
 coeff=[]
 for c in C0:
  W=np.zeros((16*16,len(P)))
  i,j=np.where((P[:,:,:3]==c).all(axis=2))
  for a in range(3):
   for b in range(3):
    if a==b:continue
    np.add.at(W,(16*P[i,j,3+a]+P[i,j,3+b],i),1/120)
  coeff.append(sparse.csr_matrix(W))
 return coeff
def pairmoments():
 _,W,K,_=typespec()
 K=(K+K.transpose((0,2,1)))/200200
 K=K*210+np.stack([np.diag(p.sum(axis=1)*15)for p in K])
 vals=np.column_stack((np.ones(24)/15,W[:,6:9],W[:,9:]/84))
 Gram=vals.T@K@vals
 return Gram
def test(mode=1,strong=1):
 P,W,K,omit=typespec()
 M=P@W
 hh=np.array([[int(k>>j&1)for j in range(4)]for k in range(16)])
 I=np.eye(16)
 simpletypes=[i for i,z in enumerate(prof.cycles)if z[0]!=4 and 6 not in z[1:]]
 G=pairmoments()[simpletypes]
 cyc=cp.Variable(len(G),nonneg=True)
 probs=cp.Variable(len(grph(4)),nonneg=True)
 T=0
 conditions=[cp.sum(cyc)==1,cp.sum(probs)==1]
 if os.environ.get("NO44"):conditions.append(cyc[-1]==0)
 for c,H in zip(C0,ingredients()):
  a,b,e=c
  h0=M[(M[:,6:9]==c).all(axis=1)&~omit,9:]
  A=np.unique(spatial.ConvexHull(np.unique(h0,axis=0)).equations.round(10),axis=0)
  # W represents disjoint, Z represents second moments of histogram
  Y=cp.Variable((16,16),symmetric=True)
  conditions.append(cp.vec(Y,order='F')==H@probs)
  d=cp.sum(Y,axis=1);r=cp.sum(d)
  Z=cp.Variable((16,16),symmetric=True)
  J=cp.diag(d)
  S=np.column_stack((np.tile([1,*c],(16,1)),hh))
  T+=S.T@Z@S
  if a!=b:
   S=S[:,[0,2,1,3,4,6,5,7]]
   T+=S.T@Z@S
  conditions.extend([Z>=0,cp.sum(Z,axis=1)==d])
  conditions.extend([cp.bmat([[cp.reshape(r,(1,1),order='C'),d[None,:]],[d[:,None],Z]])>>0])
  if mode:
   conditions.extend([4*Z-5*Y+J>>0,2*Y+J-3*Z>>0])
  if mode>=2:
   R=cp.Variable((16,16),symmetric=True)
   Q=(84*Z-J-20*Y-18*R)/45
   conditions.extend([R>=0,Q>=0,cp.sum(R,axis=1)==d])
   # S9 Johnson scheme on triples
   from levels import forward
   for t in (1,2,3):
    conditions.append(sum(float(f)*mat for f,mat in zip(forward(9,3,3)[t],[Y,Q,R,J]))>>0)
  if strong:
   V=(A[:,:4]@hh.T)*84+A[:,4,None]
   conditions.extend([V@Z<=0])
   if strong>=2:
    conditions.extend([V@Z@V.T>=-1.e-9])
   for f,t in [(hh[:,0]*hh[:,3],4*e),(hh[:,1]*hh[:,3],b),(hh[:,2]*hh[:,3],a)]:
    if t:conditions.append(84*f@Z>=t*d)
  if c==(0,0,0):
   # at least 28 distinct blocked triples
   conditions.append(84*Z[0,:]<=56*d)
   if mode>=2:
    # blocker: any triple disjoint from two unblocked ones must be blocked 
    conditions.extend([2*Y[0,0]<=d[0]])
  if a==b:
   idx=[(v&9)+((v&2)*2)+((v&4)//2) for v in range(16)]
   conditions.append(Z==Z[idx,:][:,idx])
 conditions.append(T==sum(w*q for w,q in zip(cyc,G)))
 pr=cp.Problem(cp.Minimize(100*probs[0]),conditions)
 print('dims',len(conditions),len(G),time.process_time(),flush=True)
 pr.solve(solver='CLARABEL',verbose=True,max_threads=1,max_iter=65,tol_gap_abs=1.e-7,tol_feas=1.e-7,tol_gap_rel=1.e-7)
 print('status',pr.status,pr.value,time.process_time(),flush=True)
 if probs.value is not None:
  print('cycles',np.round(cyc.value,6),flush=True)
  np.save(f"rsol{mode}{strong}.npy",probs.value)
  report(probs.value)
if __name__=='__main__':test(*map(int,sys.argv[1:]))
