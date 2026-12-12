from functools import cache
from math import comb,factorial as fac,prod
from collections import Counter
from itertools import product
@cache
def tot(k):
 return 0 if k%2 else prod(range(1,k,2))
@cache
def cc(s,l):
 if (s+l)%2 or s>l+2:return 0
 if s==0:raise ValueError
 v=tot(s+3*l)
 for a in range(1,s+1):
  for j in range(l+1):
   if (a,j)==(s,l):continue
   v-=comb(s-1,a-1)*comb(l,j)*cc(a,j)*tot(s-a+3*(l-j))
 assert v>=0
 return v
@cache
def groups(h,t,r,lo=()):
 if not h:
  if t+r==0:yieldme=[()]
  else:yieldme=[]
  return yieldme
 out=[]
 for a in range(1,h+1):
  for j in range(t+1):
   for z in range(r+1):
    x=(a,j,z)
    if x<lo or not cc(a+z,j):continue
    for p in groups(h-a,t-j,r-z,x):out.append((x,*p))
 return out
def wt(h,t,p):
 n=fac(h)*fac(t)*prod(cc(a+z,j) for a,j,z in p)
 v=prod(fac(a)*fac(j)for a,j,z in p)*prod(map(fac,Counter(p).values()))
 assert n%v==0
 return n//v
@cache
def un(p):
 q=Counter({(0,0,0):1})
 for a,b,c in p:
  q+=Counter({(i+a,j+b,z+c):u for (i,j,z),u in q.items()if i+a<=4})
 return q
def cov(p,A):
 q0=un(p)
 P=list(p);P.remove(A)
 q1=un(tuple(P))
 a,b,c=A
 return q0,Counter({(i+a,j+b,z+c):u for (i,j,z),u in q1.items() if i+a<=4})
def simulate(h,t):
 n=h+3*t
 u=groups(h,t,1)
 print('types',h,t,len(u),sum(len(set(p))for p in u))
 z=sum(wt(h,t,p)for p in u)/tot(n+1)
 print('pass',z)
 for k in (1,.1,.01,.001,.0001,.00001,.000001):
  w=[p for p in u if wt(h,t,p)/tot(n+1)*n>k]
  print(k,len(w),sum(len(set(p))for p in w),round(n*sum(wt(h,t,p)for p in w)/tot(n+1),4))
 print('top')
 for p in sorted(u,key=lambda p:-wt(h,t,p))[:12]:print(' ',p,round(wt(h,t,p)/tot(n+1)*n,4))
if __name__=='__main__':
 for h,t in [(9,10),(6,11),(12,9),(9,2)]:simulate(h,t)

