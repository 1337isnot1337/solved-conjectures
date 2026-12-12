from hbox import *
import time
tm=time.process_time
def ray(X,method=0):
 if X is None:return None
 r,n=X.shape
 keep=(X.min(1)<-1e-10)|(X.max(1)>1.e-10)
 A=csr_matrix(X[keep,:])
 m=A.shape[0]
 kw=dict(options={'threads':1,'maxiter':3000,'presolve':True,'dual_feasibility_tolerance':1.e-8,'primal_feasibility_tolerance':1.e-8})
 if method==0:
  z=linprog(np.ones(m),A_ub=-A.T,b_ub=-np.ones(n),**kw)
  if z.status:return None
  v=z.x
 elif method==1:
  z=linprog(np.r_[np.zeros(n),1.],A_ub=hstack([A,-np.ones((m,1))]),b_ub=np.zeros(m),A_eq=np.r_[np.ones(n),0.][None,:],b_eq=np.ones(1),**kw)
  if z.status or z.fun<1e-9:return None
  v=-z.ineqlin.marginals
 else:
  z=linprog(np.ones(m),A_ub=-A.T,b_ub=-np.ones(n),method='highs-ipm',**kw)
  if z.status:return None
  v=z.x
 y=np.zeros(r);y[keep]=v/v.sum()
 if (y@X).min()<1e-11:return None
 return y
def quantize(y,X):
 for exp in (4,5,6,7,8,9,10,11,12):
  b=np.rint(y*10**exp).astype(np.int64)
  if min(b@X)>.001:return b
 raise RuntimeError(('quant',y@X))
def singletst():
 z1=np.loadtxt('fscanout')[::570,:3]
 for ty in [1,0]:
  for m in [0,1,2]:
   ts=tm();n=0;vs=[]
   for z in z1:
    box=boxlo(bb(z,[.03,.03,.0006,.0001]))
    if box is None:continue
    X=mat(box,ty=ty,flags='bsegza');n+=1
    y=ray(X,method=m)
    vs.append(-1 if y is None else max(quantize(y,X)))
   print('stats',ty,m,round((tm()-ts)/n,5),vs,flush=True)
if __name__=='__main__':singletst()
