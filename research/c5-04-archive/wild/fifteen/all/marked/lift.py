from tet import *
import clarabel as cb
@__import__('functools').cache
def lift():
 E,S,Q,w=rows()
 dgm=diags[u]
 dg2=diags[v]
 Z=sp.eye(nn,format='csr')
 F=sp.vstack([Z,Z[dgm]-Z,Z[dg2]-Z,Z-Z[dgm]-Z[dg2]],format='csr')
 r=np.r_[np.zeros(3*nn),np.ones(nn)]
 # condition on constant classes via direct product equalities, optional
 H=[];cones=[];dims=[]
 for sh,n,R in psds():
  i,j=np.tril_indices(n)
  H.append(sp.csr_matrix(R*np.where(i==j,1.,np.sqrt(2.))[:,None]))
  dims.append(n);cones.append(cb.PSDTriangleConeT(n))
 K=sp.vstack(H,format='csr')
 return E,S,Q,F,r,K,cones,dims

def check(v,c):
 E,S,Q,F,r,K,cones,dims=lift()
 p=Q@c;p[S!=0]=v[S[S!=0]]
 A=sp.vstack([E,-F,-K],format='csc')
 b=np.r_[p,r,np.zeros(K.shape[0])]
 opt=cb.DefaultSettings();opt.max_threads=1;opt.max_iter=80;opt.verbose=False
 opt.static_regularization_constant=1.e-7
 opt.tol_feas=3.e-7;opt.tol_gap_abs=2.e-7
 P=sp.csc_matrix((nn,nn))
 x=cb.DefaultSolver(P,np.zeros(nn),A,b,[cb.ZeroConeT(len(p)),cb.NonnegativeConeT(len(r))]+cones,opt).solve()
 print('lift',x.status,x.r_prim,x.r_dual,x.obj_val,time.process_time(),flush=True)
 z=np.asarray(x.z)
 print('dual',np.max(abs(A.T@z)),b@z,flush=True)
 return x

def actual():
 s,*Y=read('actual.txt')
 y=Y[0]/(np.array(s)*15)
 E,S,Q,F,r,K,C,dims=lift()
 p=np.zeros(6000);p[S[S>0]]=(E@y)[S>0]
 check(p,np.eye(5)[0])
if __name__=='__main__':
 actual()
 for k in ['joined2','mind2']:
  z=np.load('../'+k+'.npz')
  w=check(z['p0'],z['cycles'])
  np.savez(k,z=w.z,y=w.x)

