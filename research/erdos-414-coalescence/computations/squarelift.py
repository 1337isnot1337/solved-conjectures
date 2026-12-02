from math import gcd,isqrt
from fractions import Fraction
from collections import defaultdict
def sieve(N):
 t=[0]*(N+1)
 for d in range(1,N+1):
  for j in range(d,N+1,d):t[j]+=1
 return t
B=1500; S=18
t=sieve(B*S*S)
for g in range(1,B+1):
 for u in range(1,S+1):
  a=2*t[g*u*u]
  if a%(u*u):continue
  d=a//(u*u)
  if isqrt(d)**2==d:continue
  for v in range(1,S+1):
   if gcd(u,v)>1 or 4*t[g*v*v] != d*v*v:continue
   for x in range(0,min(100000,10*g*u*v)):
    if (x*x-d)%g==0 and gcd((x*x-d)//g,g*u*v)==1:
     print(g,u,v,d,x,flush=True);break
