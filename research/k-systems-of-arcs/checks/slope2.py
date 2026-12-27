# exact j=2: arcs p->q on the 4-punctured sphere = +-(x,y) primitive, x odd, y even; i = |det|/2 - 1 (0 if equal)
# a path through {z,w} = centre t with two consecutive neighbours t+2s, t-2s, det(t,s)=+-1
import sys, itertools
from math import gcd
from collections import Counter
k=int(sys.argv[1]); R=4*k+8
def nz(v): return v if v>(0,0) else (-v[0],-v[1])
def i(u,v): d=abs(u[0]*v[1]-u[1]*v[0]); return 0 if d==0 else d//2-1
paths=set()
for x in range(-R,R+1):
  for y in range(-R,R+1):
    if x%2==0 or y%2 or gcd(x,y)!=1 or nz((x,y))!=(x,y): continue
    for a in range(-R,R+1):
      for b in range(-R,R+1):
        if x*b-y*a==1: paths.add((nz((x,y)),frozenset([nz((x+2*a,y+2*b)),nz((x-2*a,y-2*b))])))
def D(P,Q): return max(i(u,v) for u in (P[0],*P[1]) for v in (Q[0],*Q[1]))
X0=((1,0),frozenset([nz((1,2)),nz((1,-2))])); assert X0 in paths
C=[P for P in paths if P!=X0 and D(X0,P)<=k]
print('k',k,'candidates',len(C),'extreme coord',max(abs(c) for P in C for u in (P[0],*P[1]) for c in u),'box',R)
print('D(X0,.)',sorted(Counter(D(X0,P) for P in C).items()))
print('D-hist',sorted(Counter(min(D(P,Q),k+1) for P,Q in itertools.combinations(C,2)).items()))
