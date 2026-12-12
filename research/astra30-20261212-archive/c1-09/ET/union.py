from project6 import *
from time import time
from scipy.linalg.blas import dgemv
A=sp.load_npz('A6Z.npz')
B=np.load('proj6.npy')
p0=np.flatnonzero(np.repeat(W>0,30))
def pr(v):
 u=proj(v)
 w=u[p0]
 u[p0]-=A.T@(B@(A@w))
 return u
def grad_solve(tag='union',file='allsix.dat',dt=.001,wt=.3,niter=6000,fix=False):
 T=np.fromfile('danger.npy',dtype=np.int64,offset=128)
 target=np.where((T[X]==0).any(axis=1),wt,dt)
 target[Z]=0
 y=pr(np.fromfile(file))
 g=calc(y)
 alpha=600./np.bincount(X.ravel(),minlength=sz);alpha[W>0]=1.
 D=np.repeat(alpha,30)
 scale=6./alpha[X].sum(axis=1)
 active=(g<target+.5)&~Z
 prev=y.copy();step=.002;start=time();mom=0;rs=0
 for i in range(niter+1):
  if i in (0,5,10,20,30,50,70,100,150,200,250) or i%150==0 or i==niter:
   y=pr(y);g=calc(y)
   active|=(g<target+max(.02,.1*(120/(i+120))**.5))&~Z
   j=np.flatnonzero(active)
   L=mat(j);b=target[j];d=scale[j]
   loss=np.maximum(0,b-g[j])
   print('i',i,'t',round(time()-start,1),'n',len(j),sum(g< -1.e-7),'err %.5g min %.6g goal %.5g zero %.3g step %.4g rs %d'%(np.sqrt(d@loss**2),min(g[~Z]),min(g[target==wt]),max(abs(g[Z])),step,rs),flush=True)
   y.tofile(tag+'.dat');g.tofile(tag+'.scores')
   if min(g[~Z])>dt*.2:break
  mom+=1
  z=y+(mom-1)/(mom+2.)*(y-prev)
  r=b-L@z;l=np.maximum(0,r)
  v=pr(L.T@(l*d)*D)
  a=L@v;k=(l*d)@a
  step=min(.1,step*1.07)
  while True:
   h=np.maximum(0,r-step*a)
   dif=d@(h*h-l*l)+2*step*k
   if dif<=1.19*step*k+1.e-20:break
   step*=max(.25,min(.67,k*step/dif))
  prev=y;y=z+step*v
  if v@(y-prev)<0:mom=0;rs+=1
if __name__=='__main__':grad_solve()
