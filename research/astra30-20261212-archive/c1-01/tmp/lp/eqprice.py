from pr4 import *
def eqtest(x,hm=0,detail=False):
 l,v,dd,he=x
 d=v*gam+dd;h=gam+(d/v-gam)*hm*he
 e=h/l;r=(1+e)/2;k=l/v;T=l*v;u=1/v
 M=(1+d)/2;L=.5-d-1.5*(gam*(1+l)+h);G=M-L
 b=(2*M+L)/3
 rho=k*r-L;eta=1-L-k*(1-r);f=1-1/v**2
 mu=d-v*h;eps=mu/v**2
 pr=b-k*r+rho*M-eta*L
 delta=rho+eta-G
 C0=np.maximum(d,(L-np.sqrt(np.maximum(0,L*L-4*d/3)))/2)
 A=(1/3+C0)
 s=(d-e)/2
 chk=pr-rho*delta+rho*rho/2+2*rho*eps+2*pr*np.maximum(0,rho/np.maximum(.01,G)-1)
 test=np.minimum.reduce([.75*L*L-d,.33333-A+C0+.028,eta-f*C0,L+k*(1-r-C0/T)-A,rho,s*T-G/3,pr-G*np.maximum(0,eta-f/3),chk])
 if detail:
  print(' '.join(key+'='+str(np.round(val[0],6))for key,val in locals().items()if isinstance(val,np.ndarray)and val.ndim==1))
 return -test
for j in range(3):
 sol=de(eqtest,[(1,4.1),(1.4,3.8),(0,.047),(0,1)],args=(j%2,),seed=17+j,vectorized=True,updating='deferred',maxiter=150,popsize=12,polish=False)
 eqtest(sol.x[:,None],j%2,True)

