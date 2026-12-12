from models import *
g=np.random.default_rng(141)
for n in range(2,6):
 def score(x,k=30.):
  M=x.reshape(n,n);t=np.linalg.norm(M);a=M/t
  f,d=fg(a)
  x1=[]
  for y in (a,a.T):
   for i in range(n):
    r,D=fg(np.delete(y,i,0))
    D=np.insert(D,i,0,axis=0)
    x1.append((r,D if y is a else D.T))
  vals=np.array([v[0] for v in x1]);w=np.exp(-k*(vals-vals.min()));d-=np.tensordot(w/w.sum(),np.array([v[1] for v in x1]),axes=1)
  if k==0:return f-vals.min(),f,vals,a
  return f-vals.min()+np.log(w.sum())/k,(d/t-a*((a*d).sum()/t)).ravel()
 best=100
 for i in range(16):
  x=g.normal(size=n*n);x/=np.linalg.norm(x)
  for k in [20.,300.]:
   x=minimize(score,x,args=(k,),jac=True,method='BFGS',options={'maxiter':50,'gtol':1e-7}).x
  d,f,v,a=score(x,0)
  if d<best-1e-6:
   print(n,i,round(d,7),round(f,6),np.round(v,5),np.round(a,4),flush=True)
   best=d
