from fanotype import *
from collections import Counter
F=fano()+[7]
def graph(F,n,c):
 P=[e for e in range(1<<n)if e.bit_count()==2]
 examples={}; nums=Counter()
 for Q in combinations(P,c):
  if all(any(e&f==e for e in Q) for f in F):
   a=tuple(sum(bool(e&v)for e in Q)for v in enum((1<<n)-1))
   typ=tuple(sorted(a[:3]))+tuple(sorted(a[3:]))
   examples[typ]=' '.join(map(word,Q))
   nums[typ]+=1
 for typ in nums:print(typ,nums[typ],examples[typ])
graph(F,7,4)
