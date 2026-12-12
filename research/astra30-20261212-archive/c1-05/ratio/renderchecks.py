from math import comb,isqrt
from fractions import Fraction as F
K=10**8
def lb(s):
    return F(isqrt(s.numerator*K*K//s.denominator),K)
t=F(30195,100000)
A=[F(x,10000) for x in (0,10000,6660,5293,4838,5900,6700,7500,10000)]
n=0
for a in range(1,9):
 for b in range(a,9):
  for d in range(max(1,a+b-8),a+1):
   if a==b==d: continue
   n+=1
   g=d*lb(A[a]*A[b]/(a*b))
   c=comb(d,2)*(8-a-b+d)+d*(a-d)*(b-d)
   if c:
    g+=c*lb((1-A[a])*(1-A[b])/(comb(a,2)*comb(b,2)*(8-a)*(8-b)))
   k=lb(lb(F(a*b,32)))
   if g<t or g+F(d+c,K)>F(83,100) or k<F(728,1000)-9*(g-t):print(a,b,d,float(g),float(k),float(k+9*(g-t)-F(728,1000)))
print(n)
r=F(73,1000)
B=F(1,4)-F(1,28)+2*(r/4-F(1,56))/F(17,100)
e=1/(56*r)
print(float(B),float(e),float(2*F(728,1000)*e),float(F(574,1000)*B),.356**2)
