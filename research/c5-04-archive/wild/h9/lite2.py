from setup7 import *
from fractions import Fraction as F
from lower9 import reg
from small_components import connected
import pickle
n=45;h=24;t=7;k=n//2
vals,_,_=pickle.load(open('value45.dat','rb'))
def p(q,r):
 return prod(F((q-h)//3-i,comb(q-3*i,3))for i in range(r))
def cap(q,m):
 if q!=39:return F(1)
 l=max(m-366,208)
 u=m
 def v(x):return 1-p(q,1)*x+p(q,2)*((1-F(9,q))*x*x+8*x)/2
 return min(F(1),max(v(l),v(u)))
def top(m):
 rl=max(0,m*(m-1)-88*3*m+45*22*66)
 return 1-p(n,1)*m+p(n,2)*rl/2*max(0,1-F((t-2)*m,3*comb(39,3)))
def calc(m):
 c=10*n*comb(k,3)-(height(n,m)+1)//2
 s=F(c*t*(t-1),comb(n,3)*comb(n-3,3))*cap(n-6,m)
 z=sum(F(n*comb(t,j)*connected(j,(1,)if j%2 else (),True)*df(n+1-3*j-j%2),df(n+1))*cap(n-3*j,m)for j in range(3,t+1))
 return top(m)-s-z
d={m:calc(m)-u for m,u in vals.items()}
print(min((float(v),m)for m,v in d.items()))
for m in (330,425,510,660,696,790,900,990):
 print(m,float(top(m)),float(cap(39,m)),float(calc(m)),float(d[m]))

