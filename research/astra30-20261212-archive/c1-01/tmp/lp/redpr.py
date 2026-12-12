from red import *
import scipy.sparse as sp
def primal(prob,verbose=True):
 G,K,rec,q=prob
 m,n=G.shape
 obj=np.ones(n)
 E=sp.vstack((G,np.ones(n)),format='csc')
 z=linprog(obj,A_eq=E,b_eq=np.r_[np.zeros(m),1.],options={'threads':1,'maxiter':10000,'dual_feasibility_tolerance':1.e-8,'primal_feasibility_tolerance':1.e-8})
 if verbose:print('primal',z.status,z.nit,m,n,flush=True)
 if z.status:return None
 X=z.x
 cols=np.array([[v,g] for v,_,_,g in rec])
 p1=np.bincount(cols[:,0].astype(int),weights=X,minlength=len(q))
 n1=np.bincount(cols[:,0].astype(int),weights=X*cols[:,1],minlength=len(q))
 if verbose:print(np.round(np.column_stack([q,p1,n1,n1/np.maximum(1e-9,p1)]),6))
 return X
if __name__=='__main__':
 for h,s1,T1,alp in [(2,.095,4.4128,.3),(H,S,T,1/3),(H,S,T,.3),(H,S,.9*T,.3)]:
  print(h,s1,T1,alp)
  f=grid(h,n=1);prob=setup(f,H=h,s=s1,T=T1,alpha=alp)
  primal(prob)
