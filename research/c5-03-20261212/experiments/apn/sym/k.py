from collections import Counter
from math import gcd
def test(n,d):
 m=2**n-1
 A=[i.bit_count()-(i*d%m).bit_count() for i in range(m)]
 r=max(A); g=n-r
 if 2*r>=n:return
 K=[i for i,a in enumerate(A) if a==-r]
 H={i for i,a in enumerate(A) if a==1-r}
 P=Counter((a+b)%m for i,a in enumerate(K) for b in K[:i])
 Q={i for i,t in P.items() if t%2}-set(K)
 U=sorted(Counter(A[i]+r for i in Q).items())
 print(n,d,'r',r,'K',len(K),'H',len(H),'Q',len(Q),'e',len(Q^H),'wt',max(i.bit_count() for i in K),max((m-i*d%m).bit_count() for i in K),'Qwt',U,'size',2*len(H)>len(K)*(len(K)-1))
for n in range(3,14):
 m=2**n-1
 seen=set()
 for d in range(1,m,2):
  if d in seen or gcd(d,m)!=1:continue
  for a in (d,pow(d,-1,m)):
   for _ in range(n):
    seen.add(a);a=a*2%m
  if d!=1:test(n,d)
