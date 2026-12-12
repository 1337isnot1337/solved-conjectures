from cmath import exp,sqrt
from math import pi
def H(w):return (1+abs(w)+abs(1-w))/2
def cost(v,p):
 a=v*exp(1j*pi*p/2)
 s=(1+abs(a*a-1))**0.5
 z=(a+1)**2
 p1=(a-1)**2/z;p2=1/z;p3=a*a/z
 return (s+1)**2,abs(z)*H(p1)*H(p2), H(p3)
if __name__=='__main__':
 for v in [.1,.5,1,1.2,1.5,2,2.5,3,4,6,10,20,50,100]:
  print(v,*[round((M/P-1)/(h-1),4) for M,P,h in [cost(v,j) for j in [.01,.2,.4,.6,.8,1]]])
