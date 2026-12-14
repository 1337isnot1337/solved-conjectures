"""Supplemental deterministic replay; the theorem is the written Hall argument."""
from random import Random
from itertools import combinations
R=Random(296)
instances=0
hist=[0]*4
for n in range(3,8):
 for sample in range(45):
  while 1:
   P=[R.sample(range(n),n) for _ in range(3)]
   if len({(i,p[i]) for i in range(n) for p in P})==3*n:break
  E=sorted((i,n+p[i]) for p in P for i in range(n))
  M=R.choice([e for e in combinations(E,3) if len(set(sum(e,())))==6])
  J=[e for e in E if e not in M]
  C={0}
  while 1:
   D=C|{v for a,b in J for u,v in [(a,b),(b,a)] if u in C}
   if D==C:break
   C=D
  if len(C)!=2*n:continue
  N=[[b-n for a,b in E if a==i] for i in range(n)]
  supported=set()
  def visit(i,used,s):
   if i==n:
    supported.add(s);return
   for j in N[i]:
    if not (used>>j&1):
     visit(i+1,used|1<<j,s|(1<<M.index((i,n+j)) if (i,n+j) in M else 0))
  visit(0,0,0)
  missing=set()
  for W in range(1,(1<<(2*n))-1):
   inc=lambda e: ((W>>e[0]&1)-(W>>e[1]&1))
   OC=[inc(e) for e in J]
   m=OC.count(-1)
   if 1 in OC or not m:continue
   T=[inc(e) for e in M]
   s=T.count(-1);u=T.count(1)
   if (s,u,m) in [(1,2,1),(2,0,1),(2,1,2),(3,0,3)]:
    missing.add(sum(1<<k for k,t in enumerate(T) if t==-1))
  assert missing==set(range(8))-supported,(n,M,J,missing,supported)
  instances+=1
  for m in missing:hist[m.bit_count()]+=1
print(instances, "connected marked graphs; absent subsets by size",hist)
