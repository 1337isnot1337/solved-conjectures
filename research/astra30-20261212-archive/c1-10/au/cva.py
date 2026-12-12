import numpy as np
g=np.random.default_rng(23212)
def func(x,y,k,u,v,s):
 z=np.hypot(x-y,2*k)
 plus=((x+y+z)/2)**(1/s);minus=((x+y-z)/2)**(1/s)
 a=0.5*(plus+minus+(x-y)*(plus-minus)/z);b=plus+minus-a;c=k*(plus-minus)/z
 lo=np.full_like(k,-40.);hi=-lo
 for i in range(45):
  m=.5*(lo+hi)
  score=np.log(u/v)+2*m+(s-1)*np.log((a+c*np.exp(m))/(b+c*np.exp(-m)))
  lo,hi=np.where(score<0,m,lo),np.where(score>0,m,hi)
 return u*(a+c*np.exp(m))**s+v*(b+c*np.exp(-m))**s
def pars(n):
 x,y=np.exp(g.normal(size=(2,n)))
 return np.array([x,y,np.sqrt(x*y)*g.random(n)])
n=3999
x,y=pars(n),pars(n)
u,v=np.exp(g.normal(size=(2,n)))
for s in (1.01,1.1,1.5,2,2.5,3,4,6,10,20):
 r=func(*(x+y),u,v,s)/(func(*x,u,v,s)+func(*y,u,v,s))
 i=np.argmin(r)
 print(s,np.round([r.min(),r.max(),np.mean(r<1-1e-8)],6),np.round(np.r_[x[:,i],y[:,i],u[i],v[i]],4),flush=True)
