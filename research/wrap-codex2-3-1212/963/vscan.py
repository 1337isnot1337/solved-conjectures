from itertools import combinations
from math import ceil
def build(N,k,c):
 s=k-5
 # choose a decreasing k-tuple starting at 0 relative to its maximum
 a=[0]; T=[]
 def go(cost, sums):
  i=len(a)
  if i==k:
   for q in range(max(a[-1],ceil((cost+c)/s)),N):
    A=tuple(q-y for y in a)
    good=tuple(p for p in A if sum(abs(x-p) for x in A)+c<=s*p)
    if good:T.append((A,good))
   return
  w=min(k-i,s+i);tail=sum(min(k-j,s+j) for j in range(i+1,k))
  end=min(N-(k-i)-a[-1],(s*(N-1)-cost-c-tail)//w)
  for g in range(1,end+1):
   z=a[-1]+g
   if any(y&(x<<z) for x,y in zip(sums,sums[1:])):continue
   a.append(z);go(cost+w*g,[1]+[y|(x<<z) for x,y in zip(sums,sums[1:]+[0])]);a.pop()
 go(0,[1,1])
 return T
def scan(N,k,c,d=6):
 T=build(N,k,c)
 print(N,k,c,'templates',len(T),flush=True)
 # Choose every subset of up to d deletions, derive remaining good count.
 F=[0]*N;P=[0]*N
 for i,(A,B) in enumerate(T):
  for x in A:F[x]|=1<<i
  for x in B:P[x]|=1<<i
 P=[x for x in P if x];F=[~x for x in F]
 mn=[len(P)+1]*(d+1);ex=[None]*(d+1)
 def test(h,a,m):
  n=0
  for p in P:
   if p&m:
    n+=1
    if n>=mn[h]:break
  if n<mn[h]:
   mn[h]=n;ex[h]=tuple(j for j in range(N) if a>>j&1)
   if h>0 and n==0:return
  if h==d:return
  for i in range(N-1,a.bit_length()-1,-1):
   v=m&F[i]
   if v!=m:test(h+1,a|1<<i,v)
 test(0,0,(1<<len(T))-1)
 print(N,k,c,mn,ex,flush=True)
if __name__=='__main__':
 import sys
 for k in [6,7]:
  for c in [3,4,5]:scan(36,k,c,6)
