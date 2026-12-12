from itertools import combinations
from collections import defaultdict
from pysat.solvers import Solver
from pysat.formula import IDPool
import time,sys

def partitions(s,m,last=None):
 if not s:
  yield ()
 elif s>=2:
  for d in range(min(s,m,last or m),1,-1):
   for rest in partitions(s-d,m,d):
    yield (d,)+rest

def row(ds,i,need,up):
 if i==len(ds):
  if not need:yield ()
  return
 for e in range(min(ds[i],need,up),-1,-1):
  for r in row(ds,i+1,need-e,e if i+1<len(ds) and ds[i]==ds[i+1] else need-e):
   yield (e,)+r

def generate(ds,ids):
 if not ids:
  yield []
  return
 if max(ds)*2>sum(ds) or min(ds)<0:return
 if len(ids)==1:
  if not ds[0]:yield []
  return
 for r in row(ds,1,ds[0],ds[0]):
  # only the first row can break ties on degrees. Undo the breaking later.
  a=[(ids[0],x) for x,m in zip(ids[1:],r) for _ in range(m)]
  for b in gennext(tuple(v-m for v,m in zip(ds[1:],r)),ids[1:]):
   yield a+b
def gennext(ds,ids):
 if not ids:
  yield []
  return
 if max(ds)*2>sum(ds) or min(ds)<0:return
 if len(ids)==1:
  if not ds[0]:yield []
  return
 def seq(i,u):
  if len(ds)==i:
   if not u:yield ()
   return
  for m in range(min(u,ds[i]),-1,-1):
   for sub in seq(i+1,u-m):yield (m,)+sub
 for r in seq(1,ds[0]):
  a=[(ids[0],x) for x,m in zip(ids[1:],r) for _ in range(m)]
  for b in gennext(tuple(v-m for v,m in zip(ds[1:],r)),ids[1:]):
   yield a+b

def subsets(x):
 while x:
  yield x
  x=(x-1)&x0 if False else 0
def comb(x,r):
 return [sum(1<<i for i in y) for y in combinations([i for i in range(x.bit_length()) if x>>i&1],r)]
def check(G,D,critical=True):
 n=len(G); m=n//2; U=(1<<n)-1
 types=[sum(1<<i for i,e in enumerate(G) if t in e) for t in range(len(D))]
 # first require that the factor graph has no bridges
 if critical:
  for u,v in set(G):
   seen={u}
   skip=G.index((u,v))
   for _ in range(len(D)):
    for i,e in enumerate(G):
     if i!=skip and seen.intersection(e):seen.update(e)
   if len(seen)!=len(D):return
 P=IDPool()
 with Solver(name='cadical195') as s:
  var=lambda t,E:P.id((t,E));add=s.add_clause
  edges=defaultdict(list)
  for t,Y in enumerate(types):
   es=[x for k in range(2,min(m+1,D[t])+1) for x in comb(Y,k)]
   for e in es:edges[e].append(var(t,e))
   for i in range(n):
    if Y>>i&1:add([var(t,x) for x in es if x>>i&1])
   for e,f in combinations(es,2):
    if (e&f).bit_count()==1:add([-var(t,e),-var(t,f)])
  for x,vs in edges.items():
   for a,b in combinations(vs,2):add([-a,-b])
   for y,ws in edges.items():
    if x!=y and x&y==y:
     for a in vs:
      for b in ws:add([-a,-b])
  for x in comb(U,m+1):
   add([v for e,vs in edges.items() if x&e==e for v in vs])
  if critical:
   for i in range(n):
    dom=U^(1<<i)
    vv=[]
    for x in comb(dom,m):
     y=dom^x
     if x>y:continue
     v=P.id(('h',i,x));vv.append(v)
     for e,vs in edges.items():
      if e&x==e or e&y==e:
       for a in vs:add([-v,-a])
    add(vv)
  if s.solve():
   model=set(s.get_model())
   return [[tuple(i for i in range(n) if e>>i&1) for e in edges if (t,e) in P.obj2id and var(t,e) in model] for t in range(len(D))]

def main(n,stop=True):
 start=time.time();count=0;found=0
 for D in partitions(2*n,n-1):
  if len(D)<3 or not any(d%2 for d in D):continue
  for G in generate(D,tuple(range(len(D)))):
   count+=1
   r=check(G,D)
   if r:
    found+=1;print('BAD',D,G,r,flush=True)
    if stop:return True
  if count>5000:print(D,count,round(time.time()-start,2),flush=True)
 print('summary',n,count,found,round(time.time()-start,2),flush=True)
for m in sys.argv[1:]:
 if main(int(m)):break
