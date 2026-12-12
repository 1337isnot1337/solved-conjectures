from test import *
def su(a):
 n=len(a);X,msk,v,h=mk(n);p=np.ones(1)
 for d,m in zip(a,msk):
  p=np.bincount(m.ravel(),(d[:,None]*p[None,:]).ravel())
 q=p**2/v;r=(X==0).sum(1)
 w=np.bincount(r,q)/np.bincount(r,v)
 return w/w[0]
if __name__=='__main__':
 g=np.random.default_rng(847)
 for n in range(3,11):
  N=1500 if n<7 else 500 if n<9 else 65
  vals1=[];best=1
  for j in range(N):
   a=rds(n,g);v=su(a);vals1.append(v)
   if max(v)>best:best=max(v);B=a
  print(n,np.round(np.max(vals1,0),6),flush=True)
  if best>1.0001:print(su(B),np.round(B,3),flush=True)
