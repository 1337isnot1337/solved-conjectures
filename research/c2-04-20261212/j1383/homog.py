from linkcnt import *
from h2 import good
from itertools import permutations
ps=list(combinations(product(range(3),repeat=2),2))
def add(i,j,n,m):
 return {(3*i+s,3*j+t,3*n) for s,t in m}
def part(n,W,p=None,q=None):
 E=triples(n)
 for i,j in combinations(range(n),2):
  z=p if j==n-1 and p else W
  if q and (i,j)==(n-2,n-1):z=q
  E.update(add(i,j,n,z))
 return good(3*n+1,E)
if __name__=='__main__':
 for M in ps:
  if not part(4,M):continue
  N=[p for p in ps if part(4,M,p)]
  print(M,len(N),N[:8])
