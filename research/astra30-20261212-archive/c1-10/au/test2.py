import math
def loss(s,v,θ,r,t):
 U=r**((s-1)/2); N=r**s;T=U*r;b=math.sqrt(N);z=v*v;u=t*v
 x=(1-θ*b*v)**2/((1+θ**2)*(1+N*z))
 y=(v+θ*b)**2/((1+θ**2)*(z+N))
 m=(1+N*z)/(1+z);n=(z+N)/(1+z)
 l=r*(1-t*U)/(1-t*T)*(t*z+U)/(t*z+T)
 w=1/(1+θ*θ)
 R=w+(1-w)*N-(w+(1-w)*r)**s
 L=m*x*(1-x**(s-1))+n*y*(1-(y+l*(1-y))**(s-1))
 return L-R,u*v,1-θ*b*v,1-θ*math.sqrt(r)*u
for i in [3,4,5,6,8,10]:
 s=1+1/i;U=1-1/(5*i);r=U**(2*i);t=r*U+1e-4
 for v in [1.3,1.4]:
  print(i,r,t,v,loss(s,v,0.85,r,t),min((loss(s,v,t0/1000,r,t)[0],t0)for t0 in range(1,1110)))
