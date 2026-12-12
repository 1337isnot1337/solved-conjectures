"""Independent finite checks for the simultaneous-centre argument.
 A compressed condition has value zero if any external is selected. All absent
 costs one. Check by explicit minimum covers of both ten systems, including
 interior deletions, and all outside assignments.
"""
from itertools import product,combinations,combinations_with_replacement
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
def cover(edges, must=()):
 return next(k for k in range(11) if any(all(x in T for x in must) and all(any(x in e for x in T) for e in edges)for T in combinations(range(10),k)))
checked=Counter()
for txt in ['012 134 235 367 468 479 589','012 134 235 367 468 569 789']:
 E=[set(map(int,e)) for e in txt.split()]
 for p,q in ((0,1),(0,2),(1,0),(2,0)):
  for x,a,b in product(range(2),repeat=3):
   must=tuple(v for v,s in [(p,a),(q,b)] if not(x or s))
   assert cover(E,must)==4+int(not(x or a or b))
   checked['exteriors']+=1
   assert cover(E,must[:1])==4
   if x:
    assert all(cover(E[:i]+E[i+1:])==3 for i in range(len(E)))
def W(n,m,t):return 174*t-45*n-34*m
def V(n,m,t):return 42*t-10*n-9*m
def h(n,m,t):return 8*n+7*m+4-33*t
def D(n,m,t):return n-m
for T in ((1,0,0),(0,1,0),(0,0,1),(0,0,0),(3,1,1),(10,7,4),(17,13,7)):
 assert W(*T)==V(*T)-3*D(*T)+16-4*h(*T)
assert W(7,6,3)==3 and W(2,2,1)==16 and W(1,4,1)==-7
assert F(95,174)-F(6,11)==F(1,1914) and F(5,9)-F(95,174)==F(5,522)
assert F(95,174)-F(131,240)==F(1,6960)
assert [(n,m,t,W(n,m,t)) for m in range(1,8) for t in range(1,m+1) for n in range(m+2,2*m+2) if W(n,m,t) in (8,11)]==[(10,7,4,8)]
for e in range(1,60):
 assert -79>=11*(e-1)-45-34*e
 if e>=2:assert 3+45+34*e+90-174>11*(e-1)
 if e>=4:assert 3+90+34*e-174>11*(e-1)
 if e>=5:assert 12+45+34*e-174>11*(e-1)
# Strong/weak incidence payment. Use the largest permissible V.
# units in eighteenths. q residual, pos positive, d deficit.
def price(q,pos,d):return [27,15,0][q] if pos else [18,8,4 if d>=3 else 0][q]
valid=set()
for d in range(1,100):
 for s in (0,1,2):
  if d==1 and s>0:continue
  for v in range(-10,1+(-10 if s==0 else (3 if d==2 else 5) if s==1 else 7)):
   for l in range(4):
    q=max(s-l,0)
    pos=v>3*d
    a=price(q,pos,d)*3*d
    b=max(3*d-v,0)*18+99*l
    assert a<=b and (q or a<b)
    valid.add((q,pos,min(d,3)))
    checked['piece']+=1
# Enumerate all types that can witness Hall failure. Each endpoint given
# one type. For positive residual capacity a type pays at least its q once,
# even if all endpoints in that type belong to the very same component.
# q=2 at d=2 has the additional contact cap three.
valid=sorted(valid)
for t in (1,2,3):
 for Z in combinations_with_replacement(range(len(valid)),2*t):
  N=Counter(Z)
  if sum(valid[i][0] for i in N)>t-1:continue
  if any(valid[i][0]==2 and valid[i][2]==2 and N[i]>3 for i in N):continue
  p=min(t,sum(valid[i][1] for i in Z))+3-t
  a=sum(price(*valid[i]) for i in Z)
  b=18+9*p
  assert a>=b and (t==1 or a>b),(Z,p,a,b)
  checked['Hall',t]+=1
print('Checked',checked)

