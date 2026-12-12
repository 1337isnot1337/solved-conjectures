from exact import *
def base(a,core,D=da,S=s,y=Y,verbose=False):
 c=(y-D)/2-a;k=1-a;u=a-core
 rho=S/(c+S) if c>0 else 1
 mu=0 if c>5*S or c<=0 else min(1,4*c/(3*c+S))
 Q=2*a*k+k*max(c,0)-a*(k-D)*(1-rho)-2*S*S*mu
 R=.5-a*D-k*(a+c)
 eta=max(0,min(R/S,c/(2*S)*(D-a-c+R/k)))
 z=D+S+c+a-1
 free=rho*u*max(u-eta,0)
 # excess nonsplit
 if verbose:print('mass %.4f: i %.5f c %.5f eta %.5f cost %.6f excess %.6f'%(a,u,c,eta,.5-Q,Q+free-.5))
 return Q+free-.5
if __name__=='__main__':
 for core in [.38,.40,.42]:
  for a in np.arange(core,1-da,.005):base(a,core,verbose=True)
