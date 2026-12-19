from itertools import combinations,product
from collections import Counter
def d(a,b,c):return a[0]*(b[1]*c[2]-c[1]*b[2])+a[1]*(b[2]*c[0]-c[2]*b[0])+a[2]*(b[0]*c[1]-c[0]*b[1])
S=((1,0,0),(0,1,0),(0,0,1),(-1,-1,-1))
V=[tuple(s*v for v in b) for b in list(product(range(2),repeat=3))[1:] for s in (1,-1)]
P=[p for p in combinations(V,4) if not any(map(sum,zip(*p))) and abs(d(*p[:3]))==1]
def degree(X,Y,Z,q=(1,13,169)):
 return sum(abs(n) for a,b,c in product(X,Y,Z) if (n:=d(a,b,c)) and all(z*n>0 for z in (d(q,b,c),d(a,q,c),d(a,b,q))))
print(len(P))
C=Counter()
for a,b in combinations(P,2):
 n=degree(S,a,b);C[n]+=1
 if n==3:print(a,b)
print(C)
