from fractions import Fraction as Q
from math import isqrt
def rt(x):return Q(isqrt(x.numerator*10**6//x.denominator)+1,1000)
def test(n):
 N=n-1
 D=Q(20,n*n-4); a=1-D/2
 W=Q(n*(n*n-1),6);V=W*(n*n-4)/20
 r=Q(2*N-3,2*N+1)
 C2=r**(3-2*N)*(1+3*r*r-Q(8,3)*r*r*(1-r*r))/(8*(1-r)**2*(1-r*r)**2)
 U2=sum(Q(((n-i)*(n-i+1))**2,2*i-1)for i in range(1,n))/n**2
 V2=sum(Q((N+1-i-j-k)**2,(2*i-1)*(2*j-1)*(2*k-1))for i in range(1,N-1)for j in range(1,N-i)for k in range(1,N+1-i-j))
 v=[2*rt(C2), 2*N-1, 2*rt(U2/(2*N-1)), Q(4,n*(2*N-1)),3*rt(Q(N-1)),rt(D*V2)]
 E=sum(v)
 budget=V-(W-n+1)/2
 if n==6:budget+=16*a+9+2*(1+a+a*a)
 ask=Q(n-1,2)+12*(n-2)+E/3
 print(n,C2,U2,V2,v,"E",E,"ask",ask,"budget",budget,float(ask),float(budget));assert ask<budget
for n in [6,7,8]:test(n)
