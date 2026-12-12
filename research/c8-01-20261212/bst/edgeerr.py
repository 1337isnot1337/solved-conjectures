import math
from math import prod,exp,log
def coef(a,b=1,N=100,nosign=False):
 v=[i+1 for i in range(N+1)]
 g=v[:];x=(1-a)/a
 h=[]
 for j in range(1,N+1):
  if j>1:
   q=(a*b)**j+(a*(1-b))**j
   for V,r in [(v,q),(g,q*(-1)**(j-1))]:
    for i in range(N+1):V[i]=(V[i]+(r*V[i-j] if i>=j else 0))/(1-r)
  h.append(x**j*((v[j]+g[j])/2 if not nosign else v[j]))
 return h
def estab(a,b=1):
 t=a*b;x=(1-a)/a
 p=prod(1/(1-(-1)**(j-1)*t**j-a**j*(1-b)**j*(-1)**j) for j in range(2, max(100,int(30/(1-t)))))
 m=[0,0]+[(1-a)**j*((b**j+(1-b)**j)/(1-(-1)**(j-1)*t**j-(a*(1-b))**j)) for j in range(2,100)]
 mn=prod(1/(1-m[j]) for j in range(4,100,2))
 mp=prod(1/(1-m[j]) for j in range(3,100,2))
 g=1-m[2]-(mn-1)*mp
 return (g*p*exp(2*x), p,g)
if __name__=='__main__':
 for a in [.69,.70,.71,.72,.75,.8,.85,.9,.925,.94,.95,.96,.97,.975,.98,.985,.99,.995]:
  v=coef(a)
  A,p,g=estab(a)
  print(a,round(A,4),round(p,3),round(g,5),*(f'{sum(v[k:])/A:.4g}' for k in [0,1,2,3,4,5,6,8,10,12,16,20,30,40,60]))
