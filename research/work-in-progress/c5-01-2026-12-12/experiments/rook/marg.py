from odd import *
def info(a,i=0):
 m,n=a.shape
 c=coeff(a)
 h=c[0]
 return (h-c[1<<i])/h
g=np.random.default_rng(1864)
for n in range(2,5):
 for t in (0.50,0.65,0.72,0.82,0.9,1.0):
  for sign in [1,-1]:
   def sc(x):
    a=x.reshape(n,n);a=a*t/np.linalg.norm(a);return sign*info(a)
   best=1e6
   for j in range(4):
    x=g.normal(size=n*n);x=x if j<2 else abs(x)
    y=minimize(sc,x/np.linalg.norm(x),method='BFGS',options={'maxiter':45})
    if y.fun<best:
     best=y.fun;a=y.x.reshape(n,n);b=a*t/np.linalg.norm(a)
   print(n,t,sign,round(sign*best,6),np.round(b.ravel(),3),flush=True)
