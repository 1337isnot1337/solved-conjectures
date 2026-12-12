from itertools import combinations,permutations,product
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from functools import lru_cache
from time import process_time
import argparse

def find(sizes,costs,limit,marks):
 n=sum(sizes);V=range(n);k=n//2
 pool=IDPool(); sol=Solver(name="cadical195")
 var=pool.id;add=sol.add_clause
 e=lambda i,j:var(('e',min(i,j),max(i,j)))
 z=lambda i,j:var(('z',i,j))
 c=lambda i,j:(-z(i,j),var(('w',i,j)))
 def at(lst,q):
  # q or more
  if q<=0:return
  if q>len(lst):add([]);return
  if len(lst)<=8:
   for a in combinations(lst,len(lst)+1-q):add(a)
  else:sol.append_formula(CardEnc.atleast(lst,bound=q,vpool=pool,encoding=EncType.seqcounter))
 def both(lst,q):
  at(lst,q);at([-a for a in lst],len(lst)-q)
 def cost(p):
  return [a for x,y in zip(p,p[1:]+p[:1]) for a in c(x,y)]
 for i,j in combinations(V,2):
  add([-z(i,j),-z(j,i)])
  add([-e(i,j),z(i,j),z(j,i)])
 for i,j in permutations(V,2):
  w=c(i,j)[1]
  add([-w,z(j,i)]);add([-w,-e(i,j)]);add([w,-z(j,i),e(i,j)])
 for i,j,l in permutations(V,3):
  base=[-z(i,j),-z(j,l)]
  add(base+[z(i,l)])
  add(base+[-e(i,l),e(i,j)])
  add(base+[-e(i,l),e(j,l)])

 A=set(marks)
 for i in A:
  for j in V:
   if i==j:continue
   add([-z(j,i)])
   if j in A:add([-e(i,j)])
 for i in set(V)-A:
  add([z(j,i) for j in A])

 for i,j in permutations(V,2):
  terms=[-z(i,j),e(i,j)]
  for l in V:
   if l not in (i,j):
    a=var(('b',i,j,l));terms.append(a);add([-a,z(i,l)]);add([-a,z(l,j)])
  add(terms)
 for i in V:at([e(i,j) for j in V if i!=j],2)
 parts=[];tot=0
 for m,r in zip(sizes,costs):
  C=list(range(tot,tot+m));tot+=m
  for i,j in zip(C,C[1:]+C[:1]):
   v,w=c(i,j)
   if j in A: add([v]);add([-w])
   else: add([-v])
  if r==1:
   # a non-largest cycle cannot afford a removable vertex
   if m>2:
    for a,b,d in zip(C,C[1:]+C[:1],C[2:]+C[:2]):
     at(list(c(a,d))+[-f for f in c(a,b)+c(b,d)],4)
   else:
    add([e(*C)])
  for D in parts:
   for x,X in zip(C,C[1:]+C[:1]):
    for y,Y in zip(D,D[1:]+D[:1]):
     at(list(c(x,Y)+c(y,X))+[-f for f in c(x,X)+c(y,Y)],5)
  parts.append(C)
 # 2-connected across partition
 for C in parts:
  for x in C:
   add([e(i,j) for i in C if i!=x for j in V if j not in C])
 it=0;start=process_time()
 while sol.solve():
  it+=1;M=set(sol.get_model())
  if process_time()>start+limit:return 2
  d=[[0 if x==y else sum(a in M for a in c(x,y)) for y in V] for x in V]
  bad=False
  for a in V:
   q={int(not a)}
   while True:
    newq=q|{v for v in V if v!=a and any(e(u,v) in M for u in q if u!=v)}
    if newq==q:break
    q=newq
   if len(q)!=n-1:
    add([e(i,j) for i in q for j in V if j not in q and j!=a]);bad=True
  if bad:continue

  if k!=len(A):raise ValueError()
  mask=(1<<n)-1
  ok=[sum(1<<j for j in V if j!=i and d[i][j]==int(j in A)) for i in V]
  @lru_cache(None)
  def walk(m,i):
   if not m:return () if ok[i]&1 else None
   w=m&ok[i]
   while w:
    j=(w&-w).bit_length()-1
    rest=walk(m^(1<<j),j)
    if rest is not None:return (j,)+rest
    w &=w-1
  W=ok[0]
  while W:
   x=(W&-W).bit_length()-1
   t=walk(mask^1^(1<<x),x)
   if t is not None:
    seq=(0,x)+t
    add([(-z(i,j) if j not in A else c(i,j)[1]) for i,j in zip(seq,seq[1:]+seq[:1]) if (j not in A or i not in A)])
    bad=True
   W &=W-1
  walk.cache_clear()
  if bad:continue
  print('FOUND',n,sizes,costs,it,round(process_time()-start,3),flush=True)
  for row in d:print(''.join(map(str,row)),flush=True)
  return True
 else:
  pass
 return False


def choose(m,r):
 for p in combinations(range(m),r):
  if all(p<=tuple(sorted((i+j)%m for i in p)) for j in range(m)):yield p


for sizes,costs in [((9,3),(5,1)),((11,3),(6,1)),((8,4),(5,1)),((10,4),(6,1)),((13,3),(7,1)),((8,3,3),(5,1,1)),((10,3,3),(6,1,1))]:
 import itertools
 cnt=[0,0,0]
 for ch in itertools.product(*(choose(m,r) for m,r in zip(sizes,costs))):
  marks=tuple(i+sum(sizes[:j]) for j,q in enumerate(ch) for i in q)
  res=find(sizes,costs,1,marks)
  cnt[res]+=1
  if res==1:
   print(marks,flush=True)
   break
 print(sizes,costs,cnt,flush=True)
