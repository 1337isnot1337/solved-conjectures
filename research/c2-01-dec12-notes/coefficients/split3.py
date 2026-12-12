from math import sqrt
from functools import lru_cache
@lru_cache(None)
def basics(m):
 N=m-1;r=(2*m-5)/(2*m-1)
 c=sqrt(1/8)*r**(1.5-N)*sqrt(1+3*r*r-8*r*r*(1-r*r)/3)/((1-r)**2*(1+r))
 u=sqrt(sum(((N-j)*(N-j+1))**2/(2*j-1) for j in range(1,N)))/N
 # convolution 1/(2i-1)*(1/(2j-1)) summed over i+j=k
 h=0;b=0
 for k in range(2,N):
  h+=1/(2*k-3)
  b+=h/(k-1)*sum((N-k-l+1)**2/(2*l-1) for l in range(1,N-k+1))
 h=sum(1/(2*i-1) for i in range(1,N+1));return 1.45*N*N+2*N-1+3*sqrt(N-1),N*sqrt(h),N*h**1.5,1/sqrt(2*N-1)
def check(m,l,margin=.04,d4=4.5):
 w=m*(m*m-1)/6
 D=4*m/(l*w)
 a=1-D/2
 F=l*(w/2+2*a*(m-2))
 t=max(1./3,3-2*l*a+margin)
 if a<=0 or 4*l*a*a<3*t-3:return False
 L3=6*l*a
 L4=8*l*a
 if L3<=1 or L4<=t:return False
 b1,u1,v1,s1=basics(m)
 b2,u2,v2,s2=basics(m-1)
 b=b1+t*b2+sqrt(D)*(v1+t*v2)+2*(s1+t*s2)*u1+2*(s1+t*s2)**2/((m-1)*margin)
 b+=4/3*max(0,1-3*t)*(m-3)*L3/(L3-max(0,1-3*t))+d4*t*(m-4)*L4/(L4-t)
 return b<F
if __name__=='__main__':
 for m in range(9,101):
  k=next((i for i in range(60,201) if check(m,i/100)),200)/100
  if m<=34 or m%5==0:
   print(m,k,round((k-2/3)*(m-1),2),round((k-.8)*(m-1),2))
