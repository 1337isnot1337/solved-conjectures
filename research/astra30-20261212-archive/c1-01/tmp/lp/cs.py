from exact import *
import clarabel
from scipy.sparse import vstack,eye,csc_matrix
def solve(prob,obj=[],verbose=False,bounds=False):
 lp,(p0,n0,pi),tr,q,pr=prob
 c=np.zeros(lp.n)
 for i,k in obj:c[i]+=k
 E,f=lp.mat(lp.eq);G,h=lp.mat(lp.ub)
 v=lp.n;P=csc_matrix((v,v));A=vstack([E,G,-eye(v)],format='csc');b=np.r_[f,h,np.zeros(v)]
 opts=clarabel.DefaultSettings();opts.verbose=verbose;opts.max_threads=1
 opts.max_iter=100;opts.static_regularization_constant=1e-8
 opts.tol_feas=1e-8;opts.tol_gap_abs=1e-9;opts.tol_gap_rel=1e-9
 cones=[clarabel.ZeroConeT(len(f)),clarabel.NonnegativeConeT(len(h)+v)]
 result=clarabel.DefaultSolver(P,c,A,b,cones,opts).solve()
 X=np.array(result.x)
 resid=max(np.max(np.abs(E@X-f)),np.max(G@X-h),-np.min(X))
 if not bounds:print(result.status,round(result.solve_time,3),round(result.obj_val,6),round(resid,9),np.round(X[[p0[-1],n0[-1],p0[0],n0[0]]],6),flush=True)
 return X,resid,result
def test(H=H,pa=par,n=1,k=0,full=False,s=None):
 f=grid(H,n=n,pure=n==0)if n else grid(H,pure=True)
 param=dict(pa)
 if s:param['s']=s
 param['H']=H
 if k: param['anchor']={len(f)-1:((None if k==1 else p[0]),nu[0]),0:((None if k==1 else p[2]),(None if k==1 else nu[2]))}
 prob=mk(**param,f=f)
 lp,(a,j,c),tr,q1,pr=prob
 X,res,res0=solve(prob,[(a[-1],1)])
 if full and res<1e-5:
  print(np.round(np.column_stack((q1,X[a],X[j],X[j]/np.maximum(X[a],1e-9))),6))
  print([(t,round(X[v],5))for v,t in zip(c,tr) if X[v]>1e-6],flush=True)
if __name__=='__main__':
 for n in (0,1,2):
  for k in range(3):test(n=n,k=k,full=(k==0))
