from rd1 import *
import cvxpy as cp
import scipy.linalg as la
def check(x):
 for c,p,mu,L,U,W in moments(x):
  if c[0]<c[1]:continue
  scale=1/np.sqrt(mu)
  D=np.diag(scale)
  vv=np.sqrt(mu/84)
  N0=la.null_space(vv[None,:])
  A=cp.Variable((15,15),symmetric=True)
  X=N0@A@N0.T
  M=X+np.outer(np.sqrt(mu),np.sqrt(mu))
  R=np.diag(1/scale)@M@np.diag(1/scale)
  constraints=[A>>0,A-N0.T@D@L@D@N0>>0,N0.T@D@U@D@N0-A>>0,M>=0]
  t=cp.Variable()
  for f in bits.T[:3]:
   constraints.extend([f@R<=t*mu])
  prob=cp.Problem(cp.Minimize(t),constraints)
  prob.solve(solver='CLARABEL',max_threads=1,max_iter=100)
  print(c,prob.status,prob.value,flush=True)
if __name__=='__main__':check(np.load('shift0.035.npy')[N:])
