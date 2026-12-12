from math import comb
from itertools import product
from collections import Counter
from functools import cache
from check import strips, partitions
from tall import removals
@cache
def sub(shape, c, pi, signed=False):
 if not pi:return int(shape==(1,)*c)
 ans=0
 for j,s in removals(shape):
  if j==pi[-1]:
   height=sum(a!=b for a,b in zip(shape,s+(0,)*(len(shape)-len(s))))-1
   ans+=(-1)**(signed*height)*sub(s,c,pi[:-1],signed)
 return ans
@cache
def marked(shape,pi,t,signed):
 n=sum(shape)
 b=Counter()
 for k in pi:
  new=b.copy()
  if not b:b[()]=1;new[()]=1
  for s,m in b.items():
   if sum(s)+k<=n:new[s+(k,)]+=m
  b=new
 if not pi:b[()]=1
 return sum(v*comb(t,n-sum(q)-c)*(-1)**(signed*c)*sub(shape,c,q+(1,)*(n-sum(q)-c),signed)
   for q,v in b.items() for c in range(n-sum(q)+1))
@cache
def D(n):
 z=[1]+[0]*n
 for i in range(1,n+1,2):
  for j in range(n,i-1,-1):z[j]+=z[j-i]
 return z[n]
@cache
def P(n,d,r):
 if d<0 or r<0:return 0
 if d+r==0:return D(n)
 return sum(P(m,d-1,r)+P(m,d,r-1)+P(m,d-1,r-1) for m in range(n))
def compare(N):
 z=Counter()
 for n in range(2,N+1):
  for mu in partitions(n,n):
   t=mu.count(1);pi=mu[:n and len(mu)-t];s=n-t
   sign=(-1)**(n-len(mu))
   for d in range(min(n//2,4)+1):
    for rho in partitions(d,d):
     l=(n-d,)+rho
     a=marked(rho,pi,t,True);actual=strips(l,mu,True)
     if a!=actual:raise ArithmeticError((l,mu,a,actual))
     z['JT']+=1
     if pi and pi[0]>2*d:
      x=marked(rho,pi,t,False);y=strips(l,mu,False)
      if x!=y:raise ArithmeticError((l,mu,x,y))
      z['separated']+=1
  for d,r in product(range(5),repeat=2):
   a=sum((-1)**(n-len(mu))*comb(mu.count(1),d)*comb(mu.count(1),r) for mu in partitions(n,n))
   if a!=P(n,d,r):raise RuntimeError((n,d,r,a,P(n,d,r)))
   z['P']+=1
  strips.cache_clear()
 print(z)
compare(17)
