from hard import *
import clarabel
def feas(problem,verbose=True,detail=False):
 G,K,rec,q,J=problem
 m,n=G.shape;k=J.shape[0]
 A=sp.vstack([G,np.ones(n),J,-sp.eye(n)],format='csc')
 b=np.r_[np.zeros(m),1.,np.zeros(n+k)]
 opts=clarabel.DefaultSettings();opts.verbose=False;opts.max_threads=1;opts.tol_feas=1e-9;opts.tol_gap_abs=1e-9
 cones=[clarabel.ZeroConeT(m+1),clarabel.NonnegativeConeT(n+k)]
 result=clarabel.DefaultSolver(sp.csc_matrix((n,n)),np.zeros(n),A,b,cones,opts).solve()
 X=np.array(result.x);resid=max(np.max(np.abs(G@X)),abs(sum(X)-1),np.max(J@X),-np.min(X))
 if verbose:print(result.status,result.iterations,round(result.solve_time,3),round(resid,10),m,n,flush=True)
 if detail and resid<1e-5:
  col=np.array([[v,g]for v,_,_,g in rec]);p=np.bincount(col[:,0].astype(int),weights=X,minlength=len(q));nu=np.bincount(col[:,0].astype(int),weights=X*col[:,1],minlength=len(q))
  print(np.round(np.column_stack([q,p,nu,nu/np.maximum(1e-9,p)]),5),flush=True)
 return result
if __name__=='__main__':
 for flags in ['o','d','msofd']:
  print(flags,end=' ',flush=True);feas(gen(flags=flags),detail=True)
