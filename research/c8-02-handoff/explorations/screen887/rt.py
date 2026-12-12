from fractions import Fraction as F
from math import factorial as fac,comb

k=F(5,6)
for n in range(6,81):
    b=[ 2*F(1,i*(i-1)) - (2*k)**i/fac(i) for i in range(2,n+1)]
    b[0]+=k
    b[-1]-=(2*k)**(n+1)/fac(n+1)/(1-2*k/(n+2))
    def val(p,x):
        v=0
        for y in p[::-1]:v=v*x+y
        return v
    def bern(p,r):
        d=len(p)-1
        return [sum(p[k]*F(comb(i,k),comb(d,k)) for k in range(i+1)) for i in range(d+1)]
    def restrict(p,a,b):
        return [sum(p[j]*comb(j,i)*a**(j-i) for j in range(i,len(p)))*(b-a)**i for i in range(len(p))]
    for m in (1,2,4,8):
        low=min(min(bern(restrict(b,F(i,m),F(i+1,m)),0)) for i in range(m))
        if low>0:
            print('degree',n,'parts',m,'bound',float(low),low)
            break
    if low>0 and m<=4:break
