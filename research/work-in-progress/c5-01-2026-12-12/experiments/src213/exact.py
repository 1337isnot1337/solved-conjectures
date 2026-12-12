import numpy as np
g=np.random.default_rng(210213)
def test(s,k=40000):
 n=k
 r=np.exp(-g.uniform(.001,5,n))
 N=r**s;b=np.sqrt(N);U=r**((s-1)/2);T=U*r
 t=T+(U-T)*g.random(n)**3;t[:n//3]=T[:n//3]
 z=(1+g.exponential(1,n))/t;z[::2]=1/t[::2]
 l=r*(1-U*t)/(1-T*t)*(t*z+U)/(t*z+T)
 mu=r*(U-t)/(t-T+1e-23)*(1+z*U*t)/(1+z*T*t)
 m=(1+N*z)/(1+z);m2=(z+N)/(1+z)
 a=-np.arctan(b*np.sqrt(z));d=np.arctan(b/np.sqrt(z))
 # eigvals P = 1,w
 w=np.exp(-g.uniform(.001,13,n));w[::3]=0
 theta=g.uniform(-2,2,n);theta[:n//2]=d[:n//2]+(a[:n//2]+np.pi/2-d[:n//2])*g.random(n//2)
 def powers(x,y):
  tr=x+y*(1+w-x);D=np.sqrt(np.maximum(tr*tr-4*w*y,0.))
  p=(tr+D)/2;q=y*w/np.maximum(p,1e-30)
  f=(x*p-w*y)/np.maximum(D,1e-30)
  return p,q,f
 def entry(phi):return 1-(1-w)*np.sin(theta-phi)**2
 p,q,v=powers(entry(0),r)
 base=p**s+q**s
 p,q,v=powers(entry(d),l)
 sec=m2*(v*p**(s-1)+(entry(d)-v)*q**(s-1))
 mu=np.minimum(mu,1.e7); a1=entry(a); tr=a1-mu*(1+w-a1); extra=np.sqrt(tr*tr+4*w*mu); tp=np.where(tr>=0,(tr+extra)/2,2*w*mu/np.maximum(extra-tr,1e-30));gap=base-sec-m*tp**s
 print(s,'min',gap.min(),(gap< -1.e-10).sum(),end=' ')
 ret=[r,t,z,w,theta-d,l,a-d+np.pi/2]
 print([round(x[gap.argmin()],6) for x in ret])
if __name__=='__main__':
 for s in [1.01,1.05,1.2,1.5,1.8,1.99,2.,2.8,3.2,4,5,9,20]:test(s)
