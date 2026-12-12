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
for i in [10,20,30,40,60,100]:
 s=1+1/i
 r=(1-1/(5*i))**(2*i)
 U=r**((s-1)/2)
 for v in (1.4,1.5,1.6,1.75):
  if v*v*r*U<1:continue
  score=min((loss(s,v,t0/1000,r,r*U)[:4],t0)for t0 in range(1,1100))
  if score[0][0]<0:print(i,r,v,score)
