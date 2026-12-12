from start import *
from itertools import combinations
from collections import Counter

def check_instance(name, data,prices):
 colors=[[]for _ in range(15)]
 for c,(a,b)in zip(data,combinations(range(16),2),strict=True):colors[c-1].append((a,b))
 assert all(sorted(x for p in row for x in p)==list(range(16)) for row in colors)
 mate={v:[next(u if w==v else w for u,w in row if v in (u,w))for row in colors]for v in range(16)}
 V=range(1,16)
 def label(c,S):
  e=int(mate[0][c]in S)
  return (sum(mate[v][c] in S for v in S)//2)+4*e
 old={frozenset():[0]*15}
 def counts(v):
  c=Counter(v)
  return tuple(c[i]for i in range(7))
 for k in range(6):
  sums=0;new={}
  for T in combinations(V,k+1):
   t=frozenset(T)
   v=[label(c,t)for c in range(15)]
   y=counts(v);new[t]=v
   for u in T:
    L=old[t-{u}]
    x=counts(L)
    m=[0]*8
    for c,b in enumerate(L):
     other=mate[u][c]
     if other==0:m[b]+=1
     elif other in t:m[3+b-int(b>=4)]+=1
    sums+=gain(prices,x,y,m)
  assert sums==0
  old=new
 total=sum(suitable(counts(l))for l in old.values())
 direct=sum(int(line.split()[3])for line in Path('s_'+name).read_text().splitlines() if int(line.split()[0])<=4 and line.split()[1]=='0')
 assert total==direct
 return total

if __name__=='__main__':
 p=read_prices(Path('start-prices.txt'))
 for line in Path('../../wedge/data').read_text().splitlines():
  name,*data=line.split()
  if name in ['p0','f2','cyclic','Sharp40','PairScore']:
   print(name,check_instance(name,list(map(int,data)),p),flush=True)
