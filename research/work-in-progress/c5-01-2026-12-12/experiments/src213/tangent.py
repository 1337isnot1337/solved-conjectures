import numpy as np
g=np.random.default_rng(31)
def test(s,k=100000):
 r=np.exp(-g.uniform(.001,7,k))
 N=r**s;b=np.sqrt(N);U=r**((s-1)/2);T=U*r
 t=T+(U-T)*g.random(k)**3;t[:k//3]=T[:k//3]
 z=(1+g.exponential(1,k))/t;z[::2]=1/t[::2]
 v=np.sqrt(z);u=t*v
 J=(v-U*u,U+u*v)
 C=(v-T*u,T+u*v)
 D=np.sqrt(1+z)*np.sqrt(1+u*u)
 w1=(J[0]/D)/(C[0]/D)**((s-1)/(s+1))
 w2=(J[1]/D)/(C[1]/D)**((s-1)/(s+1))
 a1=(v*v+u*u-2*u*v*U*s*(1-r)/(1-N))/(1+u*u)/(1+z)
 a2=1-a1
 h=(u*(v*v-1)+(1-u*u)*v*U*s*(1-r)/(1-N))/(1+u*u)/(1+z)
 x=np.exp(g.uniform(-7,7,k)); x[:k//2]=(U+u*v)[:k//2]/(v-U*u)[:k//2]*np.exp(g.normal(size=k//2)/10)
 y=np.sqrt(1+x*x)
 q=2*s/(s-1)
 e=(w1**(-q+1)+x**q*w2**(-q+1))**(-2/q)
 X=g.uniform(.0001,1,k)**2; X[::3]=0; X[1::2]=r[1::2]
 ang=g.uniform(0,np.pi/2,k); ang[:k//2]=np.arctan(u[:k//2])+g.normal(size=k//2)*.05;ang=np.clip(ang,0,np.pi/2)
 a,b=np.cos(ang),np.sin(ang)
 gap=(a*a+b*b*X**s)*a1+(b*b+a*a*X**s)*a2+2*h*a*b*(1-X**s)-(e*((a+b*x)**2+X*(b-a*x)**2))**s
 print(s,gap.min(),(gap<-1e-7).sum(),[round(t[gap.argmin()],6) for t in (r,v,u,X,ang,x,w1,w2,a1,a2,h)])
for s in [1.1,1.2,1.5,1.9,2.,2.5,3,4,5,8]:test(s)
