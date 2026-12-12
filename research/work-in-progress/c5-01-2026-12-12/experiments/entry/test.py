from math import sqrt
from fractions import Fraction as F
def check(d,a,b,c):
 # u is balanced on two coordinates, v on d.
 # Evaluate the squarefree functional after expanding the grouped rows.
 S=T=F(0)
 e,fac,inv,ap=map(F,[1,1,1,1])
 for k in range(d//2+1):
  ep=e*F(d//2-k,(k+1)*d)
  for j,h in [(0,1),(1,a*a/2)]:
   for l in [0,1]:
    if k<l:continue
    m=k+j-l
    if m>d//2:continue
    t=fac
    if m==k-1:t/=2*k*(2*k-1)
    elif m==k+1:t*=(2*k+1)*(2*k+2)
    f=e*(e if m==k else ep if m==k+1 else em)*t*h*(k*(2*k-1)*b*b if l else 1)*ap/(c*c if l else 1)
    S+=f
    T+=f*inv*(1 if not j else F((d+2)**2,(d+2-2*k)*(d+1-2*k)))
  em,e=e,ep
  fac*=(2*k+2)*(2*k+1)
  inv*=F((d+2)**2,(d+2-2*k)*(d+1-2*k))
  ap*=c*c
 t=1-c*c
 L=(1+(a*a+b*b)/(2*t)+a*a*b*b*(1+2*c*c)/(4*t*t))/sqrt(t)
 return float(S),float(T),L
a,b,c=F(2,5),F(3,5),F(3,5)
for d in [8,32,128,512,2048]:
 R,P,L=check(d,a,b,c)
 print(d,R,P,L)
 print((L-R)*d,(P-L)*d)
