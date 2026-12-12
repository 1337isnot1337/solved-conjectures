from itertools import combinations,product
B = {tuple(map(int,s)) for s in '012 013 014 023 025 045 124 125 135 234'.split()}
C=range(6)
def ok(a,b,c):
 return len({a,b,c})<3 or tuple(sorted((a,b,c))) in B
D={(a,b):{c for c in C if ok(a,b,c)} for a,b in product(C,repeat=2)}
def comp(u,v):return set.intersection(*(D[x,y] for x,y in zip(u,v)))
def key(u):return ''.join(map(str,u))
if __name__=='__main__':
 for c in [0,3]:
  X=[u for u in product(C,repeat=2) if c in D[u]]
  print(c,len(X), 'conflicts', [(key(u),key(v)) for u,v in combinations(X,2) if not comp(u,v)][:30])
  print('forced',[(key(u),key(v),next(iter(comp(u,v)))) for u,v in combinations(X,2) if len(comp(u,v))==1][:20])
 for p in sorted(B):
  X=[u for u in product(C,repeat=3) if all(a in D[u[i],u[j]] for (i,j),a in zip(combinations(range(3),2),p))]
  print(p,len(X),sum(not comp(u,v) for u,v in combinations(X,2)))
