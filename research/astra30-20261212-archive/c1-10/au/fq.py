import numpy as np
import sys
def loss(x,y,k,s,r,t,u,v):
 U=r**((s-1)/2);T=r*U;N=r**s
 w=1/np.hypot(1,u)/np.hypot(1,v)
 a,b,c,d=w*(1+U*u*v),w*(v-u*U),w*(U*v-u),w*(u*v+U)
 A,B,C,D=w*(1+T*u*v),w*(v-u*T),w*(u-T*v),w*(u*v+T)
 m=a*A-c*C; h=B/b; l=D/d
 zz=np.hypot(x-y,2*k)
 plus=((x+y+zz)/2)**(1/s);minus=np.maximum((x+y-zz)/2,0)**(1/s)
 X=.5*h*(plus+minus+(x-y)*(plus-minus)/zz)
 Y=.5*l*(plus+minus-(x-y)*(plus-minus)/zz)
 K=np.sqrt(h*l)*k*(plus-minus)/zz
 xy=np.hypot(X-Y,2*K)
 full=((X+Y+xy)/2)**s+np.maximum(0,(X+Y-xy)/2)**s
 hp=b*B*x+d*D*y+2*np.sqrt(b*B*d*D)*k
 alp=a**(1+s)/A**(s-1);bet=c**(1+s)/C**(s-1)
 lo=np.zeros_like(x);hi=(alp*X**s/bet)**(1/s)
 for j in range(50):
  mm=(lo+hi)/2
  f=alp*np.maximum(0,X-K**2/(Y+mm))**(s-1)*K**2 - bet*mm**(s-1)*(Y+mm)**2
  lo,hi=np.where(f>0,mm,lo),np.where(f<=0,mm,hi)
 hm=alp*np.maximum(0,X-K**2/(Y+mm))**s-bet*mm**s
 return (full-hm-hp),full
for s in [1.05,1.2,1.5,1.85,2,2.2,2.6,3,4,5]:
 g=np.random.default_rng(731)
 n=39000
 r=np.exp(-g.exponential(1,n))
 U=r**((s-1)/2);T=r*U;N=r**s
 t=U*r**g.random(n)
 v=np.sqrt((1+g.exponential(1.6,n))/t);u=t*v
 x=g.uniform(size=n);y=1-x;k=np.sqrt(x*y)*g.random(n)**.5
 if 'rank' in sys.argv:k=np.sqrt(x*y)
 def f(x,k):return loss(x,1-x,k,s,r,t,u,v)[0]
 z,ft=loss(x,y,k,s,r,t,u,v)
 ratio=z/ft;i=np.argmin(ratio)
 eps=1.e-5
 valid=(x*y-k*k>eps*4)&(k>eps)
 A=(f(x-eps,k)+f(x+eps,k)-2*z)/eps**2
 B=(f(x,k-eps)+f(x,k+eps)-2*z)/eps**2
 H=(f(x+eps,k+eps)-f(x-eps,k+eps)-f(x+eps,k-eps)+f(x-eps,k-eps))/(4*eps**2)
 print(s,round(ratio[i],6), (ratio< -1.e-9).sum(),(valid & (A*B-H*H< -1.e-4)).sum(),*[round(l[i],4) for l in (r,t,u,v,x,y,k)],flush=True)
