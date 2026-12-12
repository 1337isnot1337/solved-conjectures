from linkcnt import *
from h2 import good
for n in [3,4,5,6]:
 for g in range(1,n//2+1):
  E=triples(n)
  s=[((i%3)+(i//3<g))%2 if i%3!=2 else None for i in range(3*n)]
  F=E|{(u,v,3*n) for u,v in combinations(range(3*n),2) if u//3!=v//3 and None not in (s[u],s[v]) and s[u]!=s[v]}
  print(n,g,good(3*n+1,F))
