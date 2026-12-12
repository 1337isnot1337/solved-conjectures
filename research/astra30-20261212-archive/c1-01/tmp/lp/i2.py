from imass import *
def imax(a,core,D0=da,S=s,y=Y,ll=.08,im=None,verb=False):
 c=(y-D0)/2-a;k=1-a;u=a-core; l=ll; z=D0+S+a+c-1
 if im is None:im=u
 rho=S/(c+S) if c>0 else 1
 mu=0 if c>5*S or c<=0 else min(1,4*c/(3*c+S))
 Q=2*a*k+k*max(c,0)-a*(k-D0)*(1-rho)-2*S*S*mu
 G0=(1+im/(2*c))**.5 if c>0 else 9999
 gm=min(rho,(G0-1)/(G0+1))
 def Hdel(d):
  # max over dI of min(rho-(1-rho)D/r,g+((rho-g)*z-(1-g)*D)/r)
  r1=max(min(u,z-d),1e-9)
  return np.maximum(np.minimum(rho-(1-rho)*d/u,gm+((rho-gm)*z-(1-gm)*d)/u),rho-(1-rho)*d/r1 if d<=z else -9999)
 F=max(Hdel(d)+Hdel(l-d) for d in np.linspace(0,l/2,20))
 c1=rho+gm+((rho-gm)*z-(1-gm)*l)/u
 c2=2*gm+((rho-gm)*2*z-(1-gm)*l)/u
 if verb:print('%.3f %.3f  rho %.3f gm %.3f  q %.6f  c1 %.4f c2 %.4f F %.4f' % (a,core,rho,gm,Q-.5,c1,c2,F))
 return Q-.5+max(0,F)*u*u/2
if __name__=='__main__':
 for core in [.38,.4,.42]:
  for a in np.arange(max(core,.42)+.001,1-da,.005):imax(a,core,verb=True)
