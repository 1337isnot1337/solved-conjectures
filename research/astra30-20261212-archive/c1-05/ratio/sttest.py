import numpy as np,sys,itertools,scipy.optimize as so,warnings
warnings.filterwarnings("ignore")
rng=np.random.default_rng(981232)
def arms(h,d,p,M=7):
 # return array min over marginal profiles at each slope k/t
 best={}
 for j in range(1,M+1):
  for i in range(M-j+1):
   m=i/j; b=(1+i*(i-1)*.5*h+j*(j-1)*.5*d-i*j*p)/j
   if m not in best: best[m]=b
   else:best[m]=np.minimum(best[m],b)
 return np.array(list(best)),np.array(list(best.values()))
def vstar(h,d,p,M=7,detail=False):
 q=len(p)
 Z=np.zeros((q+1,q+1))
 Z[0,0]=-h;Z[0,1:]=Z[1:,0]=p; Z[1:,1:]=-np.diag(d)
 slopes,ints=arms(h,d,p,M)
 a,b=np.triu_indices(len(slopes),1)
 X=(ints[a]-ints[b])/(slopes[a]-slopes[b])[:,None]
 Y=ints[None,:,:]-X[:,None,:]*slopes[None,:,None]
 X=X[(np.minimum(Y.min(axis=1)-ints[a]+slopes[a,None]*X,0)>-1e-8)&(X<=1+1e-8)&(X>=-2)]
 X=np.unique(np.r_[X,1])
 V=(ints[:,None,:]-X[None,:,None]*slopes[:,None,None]).min(axis=0)
 G=np.array([[int(i>>j&1) for j in range(q)] for i in range(1,2**q-1) if i.bit_count()>1])
 C=np.concatenate([np.broadcast_to(X[:,None,None],(len(X),len(G),1)),V[:,None,:]*G],axis=2).reshape((-1,q+1))
 A=np.vstack([Z,C]);ids=np.arange(len(A))
 res=so.linprog(np.r_[np.zeros(q+1),1],np.c_[A,-np.ones(len(A))],np.zeros(len(A)),A_eq=np.r_[np.ones(q+1),0][None,:],b_eq=[1],bounds=[(0,None)]*(q+1)+[(None,None)],options={'threads':1,'parallel':False})
 if detail:
  use=(-res.ineqlin.marginals)>1e-6
  print('opt',res.fun,'w',np.round(res.x,4),'active',np.round(np.c_[A[use],-res.ineqlin.marginals[use]],4))
 return res.fun
def ming(p,h):
 return np.maximum.reduce([(i*j*p-1-i*(i-1)*h/2)/(j*(j-1)/2) for j in range(2,10) for i in range(1,10-j+1)])
def minh(p):
 return max((m*max(p)-1)*2/(m*(m-1)) for m in range(2,9))
def test(q,minp,n):
 best=-1
 for step in range(n):
  p=np.sort(rng.choice([minp,1.,.5+.5*minp],q)) if step%2 else np.sort(rng.uniform(minp,1,q))
  h=max(minh(p),rng.choice([1.,1.5,2.,3.,4.,.5,rng.random()*2.5,0.]))
  d=ming(p,h)+rng.choice([0.,0.,0.,.5,1.,10.],q)
  v=vstar(h,d,p)
  if v>best: best=v;ans=(h,d,p)
 print('worst',q,minp,round(best,5),round(float(ans[0]),4),np.round(ans[1],3),np.round(ans[2],3),flush=True)
 if best>q/28+.00001:vstar(*ans,detail=True)
if __name__=='__main__':
 for q in [4,5]:
  for p in [.96,.9,.8,.7,.6,.52]:
   test(q,p,int(sys.argv[1]))
