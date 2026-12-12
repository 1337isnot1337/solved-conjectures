from fractions import Fraction as F
from itertools import combinations
K=[0,0,1,1,2,2]
E=[(i,j) for i,j in combinations(range(6),2) if K[i]!=K[j]]
cases=[(F(1,5),F(0)),(F(2,5),F(1)),(F(1,3),F(3,5)),(F(8,25),F(4,7))]
weights=[[1]*6,[1,2,3,4,5,6],[4,2,11,5,1,7]]
def check(w,edges):
 n=sum(w)
 a=[sum(t for i,t in enumerate(w) if K[i]==j) for j in range(3)]
 beta=min(sum(w[i]*w[j] for i,j in edges if (s>>i^s>>j)&1==0) for s in range(32))
 h=[sum(w[i]*w[j] for i,j in edges if K[i]==u and K[j]==v)-beta for u,v in combinations(range(3),2)]
 diff=[sum((w[j] if K[j]==(K[i]+1)%3 else -w[j]) for j in range(6) if tuple(sorted((i,j))) in edges) for i in range(6)]
 C=sum(a[K[i]]*w[i]*d*d for i,d in enumerate(diff))
 V=sum(w[i]*d*d for i,d in enumerate(diff))
 Q=sum(w[i]*d**4 for i,d in enumerate(diff))
 J=sum(q*q for q in h);H=sum(h)
 assert C<=sum(a[i]*a[j]*z for (i,j),z in zip(combinations(range(3),2),h))+2*J
 for s,v in cases:
  z=s*n;l=v**3;t=2*z*(1+v+v**2)/(3*(1+v))
  assert 3*V/(2*z)-Q/(2*z**3)<=(1+l)*H+2*(1-l)*J/t**2
for bits in range(1<<len(E)):
 edges={e for k,e in enumerate(E) if bits>>k&1}
 for w in weights:check(w,edges)
print(len(weights)*(1<<len(E)), 'weighted tripartite inputs, both bounds OK',len(cases),'parameter pairs')

