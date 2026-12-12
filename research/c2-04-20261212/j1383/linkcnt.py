import sys
sys.path.insert(0,'../work/research/erdos-endpoint-jumps')
import three_check
three_check.pair=lambda u,v:1<<(40*min(u,v)+max(u,v))
from three_check import *
import collections
old=forbidden(3)
def sizes(l):
 q=[options(i,j,k) for (i,j),k in zip(combinations(range(3),2),l)]
 found=set(extend(q,old))
 return found
def fmt(w):
 return tuple(' '.join('abc'[u%3]+'abc'[v%3] for u,v in combinations(range(15),2) if z & pair(u,v))for z in w)
if __name__=='__main__':
 for l in [(4,3,1),(4,2,2),(3,3,1),(3,3,2),(4,4,0),(3,2,2)]:
  v=sizes(l); print(l,len(v))
  cnt=collections.Counter(fmt(w)[0] for w in v)
  print(cnt.most_common(4))
  print([fmt(w) for w in list(v)[:2]])
