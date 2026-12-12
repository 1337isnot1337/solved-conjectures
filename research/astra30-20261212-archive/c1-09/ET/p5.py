from sdp5 import *
import sys
A=sp.load_npz('five_A.npz').tocsr(); M=sp.load_npz('flags.npz').tocsr()
W=np.load('shapes.npy')
needed=np.load('five_need.npy')
A=sp.diags(1/np.sqrt((A.power(2)).sum(1).A1))@A
def neg(T):
 u=np.empty_like(T)
 n=0
 for k in W:
  H=T[n:n+k*k].reshape(k,k)
  e,b=la.eigh(H,check_finite=False,driver='evd',overwrite_a=True)
  d=sum(e<0);v=b[:,:d]
  u[n:n+k*k]=((v*e[:d])@v.T).ravel()
  n+=k*k
 return u
def diag(A):
 return np.sqrt(A.power(2).sum(0).A1)
M=M*.07
sc=1/(.0005+np.hypot(diag(A),diag(M)))
A=(A@sp.diags(sc)).tocsr()
M=(M@sp.diags(sc)).tocsr()
g=np.random.default_rng(3).normal(size=A.shape[1])
for j in range(22):
 g=A.T@(A@g)+M.T@(M@g)
 beta=np.linalg.norm(g)
 g=g/beta
print('beta',beta,flush=True)
x=np.load('feas_inequality.npy')/sc
sm=x@sc
def f(x):
 a=A@x; h=neg(M@x)
 grad=A.T@a+M.T@h
 return grad,a@a,h@h
xold=x.copy();start=time()
def opt(niter,target,scale):
 global x,xold
 ymin=target/sc
 cap=scale-sum(target)
 assert cap>0
 step=1.02/beta
 for i in range(1,niter+1):
  y=x+(i-1)/(i+2.0)*(x-xold)
  g,err1,err2=f(y)
  v=y-ymin-step*g
  b=np.maximum(0,v)
  if b@sc>cap:
   u=np.argsort(-(v/sc))
   s=sc[u]
   d=np.max((np.cumsum(v[u]*s)-cap)/np.cumsum(s*s))
   b=np.maximum(v-d*sc,0)
  xold=x;x=b+ymin
  if i in [1,5,20,40,100,200,400] or i%750==0:
   print('s',i,round(time()-start,1),round(x@sc),np.round([err1**.5,err2**.5,np.linalg.norm(x-xold)],7),round(sum((g/sc)*target),7),round(min(g/sc)*scale,7),flush=True)
   np.save('last-p5',x*sc)
  if err1+err2<1e-12:break
if __name__=='__main__':
 opt(4200,needed,230000)
