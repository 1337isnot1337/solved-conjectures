import numpy as np,sys,time
from scipy.optimize import minimize
b=.04
def cons(z):
 s=z[:3];u=z[3:6];t=z[6:9];x=z[9:12];k=z[12:15];S=s.sum();U=u.sum();o=1-S-U-t.sum()
 f=o*u+np.roll(u,-1)*np.roll(t,1)+np.roll(t,-1)*np.roll(u,1)
 F=f.sum();L=s@(u+t);X=x.sum()
 d=X-x
 a=u-t
 bias=s*(s@a)-2*(np.roll(x,-1)*np.roll(a,1)+np.roll(x,1)*np.roll(a,-1))
 gain=(S*(X-b+L/2)-np.sum(d*d/s)-.5*k.sum())
 cc=[np.array([o,U-.16,.15985-F-X-L,gain, L-.08*(1.-S*S)]),x+f-b,k+bias,k-bias]
 if mode>=1:cc.extend([.5-s-o-t.sum()+t, .5-s-U+u])
 if mode>1:cc.extend([U-.08-u,[max(u)-.08]])
 r=u+t;h=x+f-b
 P=.25*(d*d/s-s*r*r-(.5)*(h.sum()-h))
 cc.extend([s*x-P.sum()+P])
 if mode>=2:cc.extend([.16*0+.5*s-d-s*(u+t),o+t.sum()-t+s-.16,s+U-u-.16])
 return np.concatenate(cc)
def fun(z):
 return -cons(z)[2]
rng=np.random.default_rng(123)
mode=int(sys.argv[1])
bounds=[(.08,.49)]*3+[(0,.27)]*3+[(0,.13)]*3+[(.01,.08)]*3+[(0,.06)]*3
best=-1
for it in range(8):
 z=np.r_[rng.dirichlet([11.,11.,11.])*.78,rng.dirichlet([1.,1.,1.])*.16,rng.dirichlet([1.,1.,1.])*.015,[.037]*3,[0]*3]
 m=minimize(fun,z,constraints=[{'type':'ineq','fun':lambda z: np.delete(cons(z),[2,3])}],method='SLSQP',bounds=bounds,options={'maxiter':140,'ftol':1e-11})
 if m.success and -m.fun>best+1.e-9:
  best=-m.fun
  print(it,best,m.x.round(6),cons(m.x).round(7),flush=True)
print('DONE',time.process_time())
