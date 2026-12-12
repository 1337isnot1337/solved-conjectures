from small import *
from math import sqrt,ceil,floor
@cache
def short(u,Y):
 out=[]
 for s in parts(u):
  M,N,f=rows(s,16)
  S=0.
  for t in (False,True):
   z={j:Y**j*((-1)**(j-1) if t else 1) for j in range(2,u+1)}
   S+=prod(1/(1-y) for y in z.values())*sum(m*prod(z[j]/(1-z[j]) for j in p) for p,m in N)/2
  S-=lowerstar(s,())
  c=Counter()
  for p,v in M:c[sum(p)]+=v
  out.append((S,tuple(c.items()),f))
 return out
@cache
def high(Y,m=24):
 v=[float(i+1) for i in range(m+1)]
 g=v[:]; h=[]
 for j in range(1,m+1):
  if j>1:
   q=Y**j
   for V,r in [(v,q),(g,q*(-1)**(j-1))]:
    for i in range(m+1):V[i]=(V[i]+(r*V[i-j] if i>=j else 0))/(1-r)
  h.append((v[j]+g[j])/2)
 return h
def cauchy(x,Y,m=24):
 R=floor(sqrt(1.5*(1-Y))*1000)/1000
 s=x/R
 t=s/(1-Y**(m+2)*(1+R**(m+2)))
 return 1/(1-R)**2*s**(m+1)*prod(1/(1-Y**j*(1+R**j)) for j in range(2,m+2))/(1-t) if t<1 else 1e200
def cell(a,A,b,B,pr=False):
 t=a*b
 if t>=31/32:return 100
 Y=min(.97,ceil(2000*A*sqrt(B*B+(1-B)**2))/2000)
 y=floor(2000*a*sqrt(2*b-1))/2000
 x=min((1-a)/a, (1-.5)/.5)
 e=min(.30,x*Y,1-t)
 p=prod(1/(1+Y**j) for j in range(2,19,2))*prod(1/(1-t**j) for j in range(3,18,2))
 V=e**2/(1+t**2)+e**4/(1-e**2)
 W=e**3/((1-e**2)*(1-Y**3))
 if e>=1 or V>=1 or W>=1:return -1
 g=1-V/((1-V)*(1-W))
 low=1+(p*g-1)*(1 if p*g>=1 else 1/(2*a-1))
 if low<=0 and not pr:return -1
 J=high(Y);R=cauchy(x,Y)+sum(J[j-1]*x**j for j in range(9,25))
 if low<=R and not pr:return -1
 L=sum(J[j-1]*x**j for j in range(2,9))
 if low>R+L+.01 and not pr:return low-L-R
 M=[]
 for u in range(2,9):
  val=max((S-sum(v*y**n for n,v in C))/f for S,C,f in short(u,Y))
  M.append(max(0,val)*x**u)
 if pr:print(a,A,b,B,'xyY',*(round(k,4) for k in (x,y,Y,p,g)),'low',round(low,4),'tail',round(R,4),'small',*(round(h,3) for h in M))
 return low-R-sum(M)
def rec(a,A,b,B,d=0):
 t=cell(a,A,b,B)
 if t>.01:
  return (1,t,d)
 if d>24:
  cell(a,A,b,B,True)
  raise Exception((a,b,d,t))
 if d%2==0:
  c=(a+A)/2
  z,w=rec(a,c,b,B,d+1),rec(c,A,b,B,d+1)
 else:
  c=(b+B)/2
  z,w=rec(a,A,b,c,d+1),rec(a,A,c,B,d+1)
 return (z[0]+w[0],min(z[1],w[1]),max(z[2],w[2]))
if __name__=='__main__':
 for a in [.7,.74,.79,.84,.9,.95]:
  for b in [2/3,.8,.94,1]:
   print('res',round(cell(a,a,b,b,True),4))
 print(rec(.7,1,2/3,1),short.cache_info(),high.cache_info())
