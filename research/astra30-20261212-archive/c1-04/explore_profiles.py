from zerocheck import matrix
from itertools import combinations
from collections import Counter
from random import Random
rng=Random(1451)
def test(n,mask,counts):
 c=matrix(mask,n)
 if c==None:return
 V=range(n)
 N=[{j for j in V if c[i][j]+c[j][i]==1}for i in V]
 for a,b in combinations(V,2):
  if b in N[a] or N[a]&N[b] or min(len(N[a]),len(N[b]))<2:continue
  S=N[a]|N[b]
  inside=lambda u:all(any(c[u][s]==w for s in N[u]) for w in (0,1))
  for x,y in [(a,b),(b,a)]:
   H=lambda u,s:min(c[s][j]+c[j][u] for j in N[u])
   p=[H(y,s)-H(x,s) for s in S]
   q=[h+int(s in N[y])-int(s in N[x]) for h,s in zip(p,S)]
   if max(p+q)-min(p+q)<=1:
    t=(min(p+q),max(p+q),inside(x),inside(y));counts[t]+=1
    if counts[t]==1 and t[2] and t[3]:print(n,mask,x,y,N[x],N[y],t,[k for k in combinations(V,2)if k[1] in N[k[0]]],flush=True)
if __name__=='__main__':
 counts=Counter()
 for n in range(6,12):
  for _ in range(3000):test(n,rng.getrandbits(n*(n-1)//2)&rng.getrandbits(n*(n-1)//2),counts)
  print(n,counts,flush=True)
