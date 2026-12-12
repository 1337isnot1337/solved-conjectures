from g42 import *
def proj(H):
 W=boundary(H)
 P=[p|q for p,q in combinations(W,2) if incompatible(H,p,q)]
 B=reduce(or_,P)
 T=sorted({c&B for c in covers(H)[1]})
 D=degree(H)
 v=sorted(bits(B),key=lambda x:(D[x],x))
 k=sum(v)
 L=[w for w in W if not w&B]
 state=lambda c:tuple(v.index(u) for u in bits(c&B))
 forms=lambda s:tuple(p for p in s if not any((set(p)<set(r)) for r in s))
 def top(S):
  return forms(sorted(set(state(c) for c in covers(H)[1] if c & S==S)))
 return top(0),Counter(top(x) for x in L),Counter(top(x|y)for x,y in combinations(L,2))
seen=set()
for t,H in [('T',g) for g in TENS]+list(parts()):
 if t not in seen:print(t,proj(H));seen.add(t)
