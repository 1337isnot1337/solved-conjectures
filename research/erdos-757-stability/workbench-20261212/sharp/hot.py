from wprobe import *
def misses(H):
 D=degree(H)
 V=[v for v,d in D.items() if d<3]
 S=shadows(H)
 P={p:S[x]|S[y] for p in pairs(H,V)for x,y in [tuple(bits(p))]}
 C=Counter()
 for p,q in combinations(P,2):
    if p&q:continue
    E=P[p]&P[q]
    X=[v for v in V if not v&(p|q) and not S[v]&E]
    C[len(X)]+=1
 return C
for n,m,t,H in cases11():
 if n not in [14,17] or n-m not in (2,4):continue
 K=tuple(sum(1<<i for i in e)for e in H)
 if max(degree(K).values())>3:continue
 print(n,misses(K))
 covers.cache_clear()
