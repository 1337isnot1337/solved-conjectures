from h2 import good
from linkcnt import *
def duplicate(E,i,m):
 F=E|{tuple(sorted((set(t)-{i})|{m})) for t in E if i in t}
 return F
for n in [1,2]:
 m=3*n
 E=duplicate(triples(n),0,m)
 z=m+1
 pool=list(combinations(range(m+1),2))
 B=E|{(0,m,z)}
 w=[1]*m+[.5]
 w[0]=.5
 F=[(u,v,z)for u,v in pool if (u,v)!=(0,m) and good(m+2,B|{(u,v,z)})]
 print(n,len(F),F)
 def rec(S,h,ls):
  if h>=.95*n*n:yield h,S
  for i,t in enumerate(ls):
   if good(m+2,S|{t}):
    yield from rec(S|{t},h+w[t[0]]*w[t[1]],ls[i+1:])
 c=list(rec(B,.25,F))
 print(n,len(c),max(c,key=lambda x:x[0])if c else '')
