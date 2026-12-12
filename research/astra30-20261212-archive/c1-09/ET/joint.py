from space import *
from time import time
def negp(z):
 out=[]
 for p,H in zip(P,blocks(z)):
  L=p@H@p
  e,b=la.eigh(L,driver='evd',overwrite_a=True,check_finite=False)
  k=sum(e<-1.e-12);v=b[:,:k]
  out.append(((v*e[:k])@v.T).ravel())
 return np.concatenate(out)
def mat6(j):
 return sp.csr_matrix((np.ones(6*len(j)),X[j].ravel(),np.arange(len(j)+1)*6),shape=(len(j),sz))
def conv(y,F,mu):
 t=M.T@F*mu
 z=y.copy();z[p0]-=A.T@(B@(D@t))
 return z,t
def run(file='safe.dat',tag='joint',wt=.02,dt=.0005,n=4000,mu=.08,q0=None):
 y=pr(np.fromfile(file));Q=np.zeros(M.shape[0]) if q0 is None else negp(np.load(q0)/mu)
 T=np.fromfile('danger.npy',dtype=np.int64,offset=128)
 bad=(T[X]==0).any(axis=1)
 target=np.where(bad,wt,dt);target[Z]=0
 bias=np.repeat(600./np.bincount(X.ravel(),minlength=sz),30);bias[p0]=1.
 diag=bias.reshape(-1,30)[:,0]
 d0=6./diag[X].sum(axis=1)
 prev=y.copy();qprev=Q.copy();step=.0015;start=time();mom=0;rst=0
 best=1e6;active=np.zeros(len(Z),dtype=bool);rprev=1e30
 for i in range(n+1):
  if i%20==0 or i==n:
   y=pr(y);z,h=conv(y,Q,mu);g=score(z)+h[X].sum(axis=1);diff=target-g;diff[Z]=0
   new=(diff>-.1)&~Z;active|=new
   err=np.sqrt(d0@(np.maximum(diff,0)**2))
   if i==0 or err<best:
    best=err;yb=y.copy();qb=Q.copy();z.tofile(tag+'.dat');g.tofile(tag+'.scores');np.save(tag+'Q',Q*mu)
   if i%200==0 or i in [20,40,100,n] or err>2*rprev or min(g[~Z])>0:
    print(i,round(time()-start,1),'neg',sum(g<-1.e-8),'act',sum(active),'err %.5g min %.5g wt %.5g zero %.3g step %.4g best %.5g Q %.5g rs %d'%(err,min(g[~Z]),min(g[bad]),max(abs(g[Z])),step,best,np.linalg.norm(Q)*mu,rst),flush=True)
   if min(g[~Z])>dt*.1:break
   if err>best*1.1:
    y=yb.copy();prev=y.copy();Q=qb.copy();qprev=Q.copy();mom=0;rst+=1;step*=.5
   rprev=err
   if i%200==0 or (new&~known).any():
    idx=np.flatnonzero(active);G=mat(idx);H=mat6(idx);target0=target[idx];d=d0[idx];known=active.copy()
  mom+=1
  w=(mom-1)/(mom+2.)
  b=y+w*(y-prev);c=Q+w*(Q-qprev)
  z,h=conv(b,c,mu)
  l=target0-G@z-H@h
  r=np.maximum(0,l);dr=d*r
  s=proj((G.T@dr)*bias)
  u=B@(A@s[p0])
  s[p0]-=A.T@u
  L=(M@(H.T@dr-D.T@u))*mu
  prev=y;qprev=Q
  step=min(.012,step*1.12)
  while True:
   y=b+step*s;Q=negp(c+step*L)
   dq=Q-c
   dz,dh=conv(step*s,dq,mu)
   delta=G@dz+H@dh
   obj=d@(np.maximum(0,l-delta)**2-r*r)+2*(dr@delta)
   bound=step*step*((s*s)@(1/bias))+dq@dq
   if obj*step<=1.05*bound+1.e-25 or step<1.e-10:break
   step*=max(.25,min(.68,bound/(step*obj)))
  if ((y-b)@(y-prev)+dq@(Q-qprev))<0:mom=0;rst+=1
if __name__=='__main__':run()
