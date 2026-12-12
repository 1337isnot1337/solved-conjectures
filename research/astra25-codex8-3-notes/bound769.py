from fractions import Fraction as F
from math import comb, gcd
def isprime(p):
 return p>1 and all(p%i for i in range(2,p) if i*i<=p)
def gap(d):
 m=2**d-1
 t=0
 for j in range(3,d+1):
  g=gcd(m,j**d-1)
  t+=(m//g-1)*(j**d-1)
  m=g
  if m==d+1: return t
 assert m==d+1
 return t
def special(d):
 g=(d-1)**d-(d-2)**d
 for k in range(1,min(9,d)+1):
  for l in range(0,min(20,d-k)+1):
   g+=comb(d,k)*comb(d-k,l)*(d-16)**(d-k-l)*max(0,(5**k-4**k)*10**l-(3**k-2**k)*12**l)
 neg=(d+1)**d-d**d-g+F((d+1)**d,2**d)
 pos=(d+2)**d-(d+1)**d-F(7*((d+2)**d-(d-4)**d),36)+F(d*(d-4)**(d-1),6)+F((d+4)**d,2**d)
 return neg,pos
def regular(d):
 neg=(d+1)**d-F(5*d**d,3)+F(2*(d-2)**d+2*d*(d-2)**(d-1),3)+F((d+1)**d,2**d)
 pos=(d+2)**d-(d+1)**d
 return neg,pos
def stats(d,s=None):
 if s==None:s=(d&(d-1))==0
 a,b=special(d) if s else regular(d)
 v=d**d
 g=gap(d) if isprime(d+1) else 0
 t=1+g+F((d+1)*a*b,a+b)
 upper=1+g+max(min(j*b,(d+1-j)*a) for j in range(d+1))
 print(d,s, *(round(float(u),8) for u in [a/v,b/v,F(g,v),t/v/d,upper/v/d]))
if __name__=='__main__':
 for d in range(6,70):
  if isprime(d+1) and d!=8:stats(d)
 for d in [16,18,24,30,40,64,128,256,1000]:stats(d,True)
 for d in [100,256,1000]: stats(d,False)
