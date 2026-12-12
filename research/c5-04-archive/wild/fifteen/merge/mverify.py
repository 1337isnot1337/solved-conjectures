from itertools import combinations
from collections import Counter
from math import comb
from pathlib import Path
def check(name,C):
 n=len(C)
 s=(n-1)//2
 assert s>=5 and n==2*s+1
 assert Counter(p for c in C for p in c)==Counter((a,b)for a,b in combinations(range(n+1),2))
 H=Counter();Y=Counter();groups=[]
 for c in C:
  assert sorted(sum((list(t) for t in c),[]))==list(range(n+1))
  c=sorted(c);v=1<<(c[0][1]-1)
  P=[(1<<(a-1))+(1<<(b-1))for a,b in c[1:]]
  H.update(v+p for p in P)
  Y.update(sum(w)for w in combinations(P,3))
  groups.append((v,P))
 m=len(H)
 D=L=0
 for x,k in Y.items():
  a=0;b=0;u=x
  while u:
   if u.bit_count()==3 and (x^u)>u:
    a+=(u in H and x^u in H);b+=(u not in H and x^u not in H)
   u=(u-1)&x
  D+=k*a;L+=k*b
 E=Q=T=fcount=0
 for v,P in groups:
  t=d=0
  for h,i in enumerate(P):
   a=i&-i;b=a^i
   r={j for j in P if j!=i and j|a in H}
   u={j for j in P if j!=i and j|b in H}
   d+=len(r)*len(u)-len(r&u)
   t+=len(r)+len(u)
  T+=t;E+=d
  assert d<=min((s-1)*(s-2),(s-2)*t//2)
  for x in H:
   if v&x:continue
   z=[p for p in P if p&x]
   if len(z)==3:
    fcount+=1
    if sum(z)^x in H:Q+=1
 assert fcount==(n-6)*m+n*s
 assert T==3*m-n*s and D*2==2*E+Q
 assert D<=((n-6)*m+n*s)//2+min(n*(s-1)*(s-2),(s-2)*(3*m-n*s)//2)
 assert L==10*n*comb(s,3)-(3*s+n-12)*m+(s-3)*n*s+D
 print(name,n,m,D,L,E,Q//2,flush=True)

for l in Path('../../wedge/data').read_text().splitlines():
 name,*z=l.split()
 check(name,[[p for p,c in zip(combinations(range(16),2),map(int,z))if c==k]for k in range(1,16)])
for n in range(11,36,2):
 check("round"+str(n),[[(0,i+1)]+[tuple(sorted((1+(i+j)%n,1+(i-j)%n)))for j in range(1,(n+1)//2)]for i in range(n)])

