from itertools import combinations
from pathlib import Path
from math import comb
import re,sys
t=sorted(sum(1<<i for i in q) for q in combinations(range(9),3))
a=[(i,j,t.index(511^x^y))for i,x in enumerate(t) for j,y in enumerate(t) if i<j and x&y==0 and y<511^x^y]
assert len(a)==280
parts=[sum(1<<k for k in q)for q in a]
source=Path(sys.argv[1]).read_text().split('def families : List Nat :=',1)[1].split(']',1)[0]
u=list(map(lambda x:int(x,16),re.findall('0x[0-9a-f]+',source)))
assert len(u)==285
mins=[999]*2;ct=0
neighbors=[sum(1<<j for j,y in enumerate(t) if (x&y).bit_count()==2)for x in t]
def gaps(m):
 v=sum((neighbors[i]&m).bit_count()for i in range(84)if m>>i&1)//2
 w=sum(not p&m for p in parts)
 return v+10*w-150,2*v+3*m.bit_count()+23*w-420
for x in u:
 assert min(gaps(x))>=0
 for k in (1,2):
  for d in combinations([i for i in range(84)if x>>i&1],k):
   y=x^sum(1<<i for i in d)
   m=gaps(y)
   assert min(m)>=0
   mins=[min(i,j)for i,j in zip(mins,m)]
   ct+=1
print(len(u),ct,mins)

