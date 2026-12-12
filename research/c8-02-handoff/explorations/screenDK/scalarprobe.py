import numpy as np
rng=np.random.default_rng(319)
mx=np.zeros(5)
def case(x):
 global mx
 z,l,p0,d0,R=x
 v=z/np.exp(l);p=p0*(1-1/z);d=d0*np.minimum(v,1);t=(1-d)/v
 y=np.expm1(l);be=y*(1-d)/z;al=y*d/z
 h=1+np.log(z)-p/2
 G=(1+d*(1+t))/(1+t)**2;C=np.maximum(1-1/v-p,0)
 kap=np.where(R<.5,.75,.6875)
 tau=np.minimum(1,kap*R)
 A=2*(1-tau)/(1+tau)**3
 B=4*tau*tau/(1+tau)**3/h/kap
 extra=np.where(R<.5,al*C*.2,0)
 psi=l/(-np.expm1(-l))
 T=kap*be*h/l
 errors=np.vstack([be*G-A*be-B*l-extra,A*R+B*h-R*(R+2)/(1+R)**2,be*G-2*be/(1+T)**2-extra, np.maximum(.75*(1+l)-psi,-1),3*h-(4+v-d)*psi-1.5*C])
 if errors.max()>2e-9:
  i,j=np.unravel_index(errors.argmax(),errors.shape)
  print('counter',i,errors[i,j],x[:,j]);raise SystemExit
 mx=np.maximum(mx,errors.max(1))
for i in range(38):
 n=150000
 z=1+np.exp(rng.uniform(-9,6,n));l=np.exp(rng.uniform(-14,2.5,n))
 p=rng.random(n);d=rng.random(n) if i%2 else 1-np.exp(rng.uniform(-15,0,n))
 R=np.exp(rng.uniform(-10,5,n))
 case(np.stack([z,l,p,d,R]))
print('checked',38*n,'max excess',mx)
