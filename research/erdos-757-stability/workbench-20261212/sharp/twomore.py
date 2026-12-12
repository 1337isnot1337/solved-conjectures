from g42 import *
def bad(H):
 d=degree(H);W=boundary(H);s=shadows(H)
 P={p:s[a]|s[b]for p in (a|b for a,b in combinations(W,2))for a,b in [tuple(bits(p))]}
 inc=Counter(v for a,b in combinations(W,2) if not s[a]&s[b]for v in (a,b))
 tp=lambda x:"L" if d[x]==1 else ("N" if inc[x] else "o")
 for a,b in combinations(P,2):
  if a&b:continue
  E=P[a]&P[b]
  Y=[v for v in W if not s[v]&E and (d[v]==1 or not v&(a|b))]
  if len(Y)>1: yield tuple(sorted(''.join(sorted(tp(v)for v in bits(p))) for p in [a,b])),tuple(sorted(tp(v)+('*' if v&(a|b) else '')for v in Y)),(a,b,Y)
C=Counter()
for t,H in [('T',g)for g in TENS]+list(parts()):
 for a,b,w in bad(H):
  C[t,a,b]+=1
  if C[t,a,b]==1:print(t,a,b,[p.bit_length()-1 for e in w[:2]for p in bits(e)],[v.bit_length()-1 for v in w[-1]])
 covers.cache_clear()
print(C)
