from check_apex import *
from math import pi,exp,sqrt
from itertools import permutations
from random import Random
from functools import cache
from collections import Counter
s=128
print("constants", 8*s**6*exp(-.215*s), 2*1296/pi,
      216/sqrt(2*pi)*(.999*(1.09**-1.5-.002)-54/s)-4*exp(-.43*s)*s**4.5,
      (16+s*(2+8*pi/(3*sqrt(3))))/(s+1), .51*(826*7+50)/s, flush=True)
@cache
def nom(s):
 if not s:return [1]
 p=nom(s-1)
 return [sum(p[max(0,k+1-s):k+1])for k in range(len(p)+s-1)]
rng=Random(14)
count=0
for s in list(range(1,18))+[21,44,67]:
 g=nom(s)
 for k in range(s//2+1):
    r=s-k
    x=nom(k)
    y=nom(r)
    for j in set([0,len(g)-1,len(g)//2]+[rng.randrange(len(g))for _ in range(4)]):
      assert g[j]==sum(x[a]*y[j-a] for a in range(len(x)) if 0<=j-a<len(y))
      count+=1
    for u in {0,s//2,rng.randrange(s//2+1)}:
      e,c=shifts(s,k,u)
      if s<14:
        assert c==sum(abs(u+k-2*(n&((1<<u)-1)).bit_count()-e) for n in range(1<<s)if n.bit_count()==k)
    if k<s//2:g=split(g,k,r)
print("direct product checks",count,flush=True)
def score(P,i,j):
 return int(i>j) if max(i,j)<s else int(j in P) if i==s else int(i not in P)
@cache
def children(s,mask):
 if not s:return [1]
 p=[0]*(s*(s+1)//2+1)
 for i in range(s+1):
    f=nom(s) if i==s else children(s-1, (mask&((1<<i)-1))|((mask>>(i+1))<<i))
    d=mask.bit_count()if i==s else i+1-((mask>>i)&1)
    for h,v in enumerate(f):p[h+d]+=v
 return p
n=0
for s in range(1,7):
 for mask in range(1<<s):
    P={i for i in range(s) if mask>>i&1}
    f=Counter()
    W=[[score(P,i,j)for j in range(s+1)]for i in range(s+1)]
    for l in permutations(range(s+1)):f[sum(W[i][j] for a,i in enumerate(l)for j in l[a+1:])]+=1
    assert list(map(lambda i:f[i],range(s*(s+1)//2+1)))==children(s,mask)
    n+=1
print(n,"direct permutation profiles")
