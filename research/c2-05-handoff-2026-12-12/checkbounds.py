from math import comb
from itertools import combinations,product
for r in range(4,401):
 n=comb(2*r,r)
 assert comb(2*r-2,r)+comb(r+2,r)+1<n//2
 assert n//4+r+2<n//2
 for a in range(r,2*r) if r<=50 else []:
  for b in range(r,a+1):
   c=min(4*r-a-b,b)
   if c>=r:
    f=(comb(a,r)//2 if a==2*r-1 else comb(a,r))+comb(b,r)+comb(c,r)
    assert f<n//2
blocks=[set(range(9))-set(range(i,i+3)) for i in (0,3,6)]
T=[[frozenset(e) for e in combinations(w,4)] for w in blocks]
assert all(len(e&f)>=2 for t in T for e,f in combinations(t,2))
def valid(c):return all(len(set(c[x] for x in e))>1 for t in T for e in t)
assert not any(valid(c) for c in product(range(2),repeat=9))
assert valid([0]*3+[1]*3+[2]*3)
print('Local two-type size inequalities through 400, support enumeration through 50, example: 45 quadruples, all 512 binary colorings and a 3-coloring passed.')
