from itertools import product,permutations
from collections import Counter
from functools import lru_cache

@lru_cache(None)
def poly(w):
    n=len(w)
    if n==1:return [1]
    p=[0]*(1+sum(sum(max(v,0) for v in row) for row in w))
    for i,row in enumerate(w):
        d=sum(max(v,0) for v in row)
        sub=tuple(a[:i]+a[i+1:] for j,a in enumerate(w) if j!=i)
        for j,v in enumerate(poly(sub)):
            p[d+j]+=v
    return p

def graph(s,edge,rows):
    m=[[0]*(s+1) for _ in range(s+1)]
    h=0
    for i in range(s):
        m[s][i]=rows[i];m[i][s]=-rows[i]
        for j in range(i+1,s):
            m[i][j]=1 if (edge>>h)&1 else -1
            m[j][i]=-m[i][j]
            h+=1
    return tuple(map(tuple,m))

def unim(p,l):
    return all(p[k]>=p[k-l] for k in range(l,(len(p)+l)//2))

for s in range(1,6):
  import itertools
  for b in (2,3,4):
    if s==6 and b>2:break
    bad={}
    count=0
    for a in itertools.combinations_with_replacement(range(-b,b+1,2),s):
       if sum(a)<0:continue
       if max(map(abs,a))<b:continue
       for edge in range(1<<(s*(s-1)//2)):
           count+=1
           p=poly(graph(s,edge,a))
           for l in (b-1,b,b+1,b+2):
               if l not in bad and not unim(p,l):bad[l]=(a,edge,p)
       if poly.cache_info().currsize>30000:poly.cache_clear()
    print(s,b,count,sorted(bad.keys()),bad.get(b,[]),bad.get(b-1,[]),flush=True)
