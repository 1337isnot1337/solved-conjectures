from problem import *
import sys
def fit(tag,niter=2500,alpha=0.,force=0.,wcp=1.,init=None):
 target=wcp*(cp>0).astype(float)+force;wt=np.ones(N)
 # row normalization inherited from inverse parent frequencies
 bias=2000./np.bincount(X.ravel(),minlength=n)
 wt=6./bias[X].sum(axis=1)
 bias=np.repeat(bias,30)
 y=np.zeros(m)if init is None else proj(np.fromfile(init+'.dat'))
 y0=y.copy();mom=0;step=1.e-5;start=time();best=1.e18
 p=cp>0;rst=0
 for k in range(niter+1):
  mom+=1;z=y+(mom-1)/(mom+2.)*(y-y0)
  g=score(z,alpha)
  r=target-g;l=np.maximum(0,r)
  v=proj(adj(l*wt,alpha)*bias)
  v1=score(v,alpha);s=(l*wt)@v1
  if k in [0,1,5,10,20,50,100,niter]or k%200==0:
   err=np.sqrt(wt@l**2)
   print('k',k,'t',round(time()-start,1),'act',sum(r>0),sum((r>0)&p),'loss %.5g min %.4g mincp %.5g mean %.4g defect %.5g step %.3g resets %d'%(err,min(g),min(g[p]),np.mean(g[p]),min(defect(z)),step,rst),flush=True)
   if err<best:
    best=err;z.tofile(tag+'.dat');g.tofile(tag+'.scores');l.tofile(tag+'.dual')
   if min(g)>0 and min(g[p])>wcp*.99:break
  step=min(.025,step*1.1)
  while True:
   h=np.maximum(0,r-step*v1)
   gap=wt@(h*h-l*l)+2*step*s
   if gap<=1.18*step*s+1e-13:break
   step*=max(.25,min(.68,s*step/gap))
  y0=y;y=z+step*v
  if (y-y0)@(v/bias)<0:mom=0;rst+=1
if __name__=='__main__':
 fit(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),sys.argv[6] if len(sys.argv)>6 else None)
