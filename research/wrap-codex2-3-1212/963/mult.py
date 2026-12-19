from itertools import combinations
from math import gcd
from real import cost
def full(P,k,cut=10**7):
 M=1<<(k+1);w=M*max(P);best=10;B=None;ct=0
 for x in reversed(P):
  for t in range(M//2,M*x//2+1,M):
   for i in range(k+1):
    a=t>>i
    z=[];s=0
    for j in range(k,-1,-1):
     h=x<<j;v=min(abs((a*y)%(2*h)-h) for y in P)
     z.append(v);s+=v
     if s>=best*x:break
    else:
     if s<best*x:best=s/x;B=(a,x,z)
    ct+=1
    if ct==cut:return best,B
 return best,B
def exact(P,k):
 M=1<<(k+1);best=10;B=None
 for x in reversed(P):
  for a in range(1,M*x//2+1):
   if a%M==0:continue
   z=[];s=0
   for j in range(k,-1,-1):
    h=x<<j;v=min(abs((a*y)%(2*h)-h) for y in P)
    z.append(v);s+=v
    if s>=best*x:break
   else:
    if s<best*x:best=s/x;B=(a,x,z)
 return best,B
if __name__=='__main__':
 for k in range(2,7):
  m=1<<k
  for st,step in [(1,2),(2,3),(100,1),(2*m+1,2),(1,4),(3,4),(1,6),(3,2)]:
   P=list(range(st,st+m*step,step))
   print(k,st,step,cost(P,k),exact(P,k) if k<=4 else '',flush=True)
