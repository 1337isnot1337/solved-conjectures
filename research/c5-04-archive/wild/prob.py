import math,itertools
from fractions import Fraction as F
def m(d):
 return math.prod(range(1,d+1,2))
def partition(n):
 return [1]+[3]*(n//3-(n%3!=0))+([3+n%3] if n%3 else [])
def prob(n,s):
 return F(m(s)*m(n+1-s),m(n+1)) if s%2==0 else 0
for n in range(15,56,2):
 q=partition(n)
 p={}
 for a in range(2,len(q)):
  for s in itertools.combinations(q,a):
   d=sum(s)
   if d%2 or d>(n+1)//2:continue
   t=(sum(s),int(1 in s),int(max(q) in s))
   p[t]=p.get(t,0)+n*prob(n,d)/(2 if 2*d==n+1 else 1)
 print(n,'%.3f'%sum(p.values()),' '.join(f'{s}:%.3f'%v for s,v in list(p.items())[:6]))
