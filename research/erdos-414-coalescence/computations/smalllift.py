import ast,math,re
from math import prod,isqrt,gcd
def factors(n):
 f={};p=2
 while p*p<=n:
  while n%p==0:f[p]=f.get(p,0)+1;n//=p
  p+=1
 if n>1:f[n]=1
 return f
def feasible(p,a,d):
 e=0
 while d%p==0:d//=p;e+=1
 if e==a:return True
 if e>a:return a%2==0
 if e%2:return False
 if p!=2:return pow(d,(p-1)//2,p)==1
 diff=a-e
 return (d%4==3 if diff==1 else d%8==5 if diff==2 else d%8==1)
res=[]
for line in open('ratio.log'):
 u,U,v,V=re.match(r'(\d+) (\{.*?\}) (\d+) (\{.*?\})',line).groups();u,v=int(u),int(v);a=ast.literal_eval(U)|ast.literal_eval(V); g=prod(p**e for p,e in a.items())
 if g>10**10:continue
 for k in range(1, min(40000,10**10//g)+1):
  if gcd(k,u*v)!=1:continue
  b=a|factors(k);A={p:e+2*factors(u).get(p,0) for p,e in b.items()};j=2*prod(e+1 for e in A.values());
  if j%(u*u):continue
  d=j//(u*u)
  if isqrt(d)**2==d or not all(feasible(p,e,d) for p,e in b.items() if e):continue
  res.append((g*k,u,v,d,b))
  if len([x for x in res if x[1:3]==(u,v)])>=7:break
for r in sorted(res)[:30]:print(r)
