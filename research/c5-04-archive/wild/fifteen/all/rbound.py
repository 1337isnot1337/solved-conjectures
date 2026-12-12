from rd1 import *
def test(v):
 for c,p,mu,L,U,W in moments(v):
  if c[0]<c[1]:continue
  alpha=np.outer(mu,mu)
  sig=[]
  for i,f in enumerate(bits.T[:3]):
   u=24
   t=np.eye(16)
   h=f@U@f
   v=min(h,(u-f@mu)*(f@mu))
   radius=U-L
   # use Schur complement of (U-M, M-L) on f
   mid=f@(alpha+(L+U)*.5)
   lower=mid-.5*np.sqrt(np.maximum(0,np.diag(radius)*(f@radius@f)))
   sig.append(('th',i,(lower-u*mu).max()))
   # quick feasibility test for E fm
   import cvxpy as cp
   x=cp.Variable(16);vv=cp.Variable()
   constraints=[x>=0,x<=u*mu,x@np.ones(16)==84*(f@mu),vv==f@x-(f@mu)**2,
    cp.bmat([[cp.Constant(U),cp.reshape(U@f-(x-mu*(f@mu)),(16,1),order='C')],[cp.reshape(U@f-(x-mu*(f@mu)),(1,16),order='C'),cp.reshape(h-vv,(1,1),order='C')]])>>0]
   pr=cp.Problem(cp.Minimize(0),constraints)
   pr.solve(solver='CLARABEL',max_threads=1)
   sig.append((i,pr.status))
  print(c,sig,flush=True)
if __name__=='__main__':test(np.load('shift0.035.npy')[N:])
