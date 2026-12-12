from newt import *
from time import time
def solver(file='nt.dat',tag='safe',wt=.010,dt=.00001,n=6000):
 y=pr(np.fromfile(file));T=np.fromfile('danger.npy',dtype=np.int64,offset=128)
 b=(T[X]==0).any(axis=1)
 target=np.where(b,wt,dt);target[Z]=0
 bias=np.repeat(600./np.bincount(X.ravel(),minlength=sz),30);bias[p0]=1.
 diag=bias.reshape(-1,30)[:,0]
 d0=6./diag[X].sum(axis=1)
 prev=y.copy();step=.002;start=time();mom=0;rst=0
 best=1e6;active=np.zeros(len(Z),dtype=bool);rprev=1e30
 for i in range(n+1):
  if i%20==0 or i==n:
   y=pr(y);g=score(y);diff=target-g;diff[Z]=0
   new=(diff>-.12)&~Z;active|=new
   err=np.sqrt(d0@(np.maximum(diff,0)**2))
   if i==0 or err<best:
    best=err;y.tofile(tag+'.dat');g.tofile(tag+'.scores')
   if i%200==0 or i in [20,40,100,n] or err>2*rprev or min(g[~Z])>0:
    print(i,round(time()-start,1),'neg',sum(g<-1.e-8),'act',sum(active),'err %.5g worst %.5g wt %.5g zero %.2g step %.4g best %.4g resets %d'%(err,min(g[~Z]),min(g[b]),max(abs(g[Z])),step,best,rst),flush=True)
   if min(g[~Z])>dt*.2:break
   if err>rprev*1.1:
    y=np.fromfile(tag+'.dat');prev=y.copy();mom=0;rst+=1;step*=.5
   rprev=err
   if i%200==0 or (new&~known).any():
    J=np.flatnonzero(active);A=mat(J);t=target[J];d=d0[J];known=active.copy()
  mom+=1
  z=y+(mom-1)/(mom+2.)*(y-prev)
  l=t-A@z;r=np.maximum(0,l)
  v=pr((A.T@(d*r))*bias)
  a=A@v;k=(d*r)@a
  step=min(.015,step*1.09)
  while True:
   h=np.maximum(0,l-step*a)
   gap=d@(h*h-r*r)+2*step*k
   if gap<step*k*1.07+1.e-23:break
   step*=max(.3,min(.68,k*step/gap))
  prev=y;y=z+step*v
  if v@(y-prev)<0:mom=0;rst+=1
if __name__=='__main__':solver()
