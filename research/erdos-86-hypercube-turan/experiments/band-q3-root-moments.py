from collections import defaultdict
from itertools import combinations, permutations
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

cube_edges = [(x,x|1<<i) for i in range(3) for x in range(8) if not x>>i&1]
edge_index = {e:i for i,e in enumerate(cube_edges)}
cube_squares = []
for i,j in combinations(range(3),2):
 k = next(k for k in range(3) if k not in (i,j))
 for b in (0,1<<k):
  a,c,d = b|1<<i,b|1<<j,b|1<<i|1<<j
  cube_squares.append((b.bit_count(),[edge_index[e] for e in ((b,a),(b,c),(a,d),(c,d))]))
automorphisms = []
for axes in permutations(range(3)):
 def permute(x):
  return sum((1<<axes[i]) for i in range(3) if x>>i&1)
 automorphisms.append([edge_index[permute(x),permute(y)] for x,y in cube_edges])

orbits = {}
for r in range(-2,3):
 bits=sum((1<<i) for i,(x,y) in enumerate(cube_edges) if 0<=r+x.bit_count()<3)
 orbits[r] = []
 for mask in range(1<<12):
  if mask&~bits or any(all(mask>>e&1 for e in edges) for w,edges in cube_squares):
   continue
  orb={sum(1<<perm[i] for i in range(12) if mask>>i&1) for perm in automorphisms}
  if mask==min(orb):
   orbits[r].append((mask,orb))

def lp(steps):
 indices={}
 def var(key):
  if key not in indices:
   indices[key]=len(indices)
  return indices[key]
 eq=[]
 def equal(terms,value):
  row=defaultdict(float)
  for key,val in terms:
   if val:
    row[var(key)]+=val
  eq.append((row,value))
 moments={}
 for r in range(-2,3):
  equal([((r,mask),1) for mask,orb in orbits[r]],1)
  for rank in range(4):
   w=r+rank
   P = [0] if not 0<=w-1<3 else np.linspace(0,1,steps+1)
   Q = [0] if not 0<=w<3 else np.linspace(0,1,steps+1)
   vals=[(p,q) for p in P for q in Q]
   if w not in moments:
    moments[w]=vals
    equal([(('m',w,i),1) for i in range(len(vals))],1)
   vertices=[x for x in range(8) if x.bit_count()==rank]
   for a in range(rank+1):
    for b in range(4-rank):
     terms=[]
     for mask,orb in orbits[r]:
      c=0
      for m in orb:
       for x in vertices:
        n1=sum((m>>i)&1 for i,(u,v) in enumerate(cube_edges) if v==x)
        n2=sum((m>>i)&1 for i,(u,v) in enumerate(cube_edges) if u==x)
        c+=int((n1,n2)==(a,b))
      terms.append(((r,mask),c/(len(orb)*len(vertices))))
     for i,(p,q) in enumerate(vals):
      prob=comb(rank,a)*p**a*(1-p)**(rank-a) * comb(3-rank,b)*q**b*(1-q)**(3-rank-b)
      terms.append((('m',w,i),-prob))
     equal(terms,0)
 for r in range(-1,3):
  for qmask in range(16):
   terms=[]
   for sign,s,weight in [(1,r,0),(-1,r-1,1)]:
    for mask,orb in orbits[s]:
     c=sum(sum((m>>e&1)<<j for j,e in enumerate(edges))==qmask for m in orb for w,edges in cube_squares if w==weight)
     terms.append(((s,mask),sign*c/(3*len(orb))))
   equal(terms,0)
 rr,cc,vv=[],[],[]
 for j,(row, value) in enumerate(eq):
  for i,v in row.items():
   rr.append(j)
   cc.append(i)
   vv.append(v)
 M=coo_matrix((vv,(rr,cc)),shape=(len(eq),len(indices))).tocsr()
 obj=np.zeros(len(indices))
 for mask,orb in orbits[0]:
  obj[var((0,mask))]=-sum((mask>>i&1)/[3,6,3][x.bit_count()] for i,(x,y) in enumerate(cube_edges))
 out=linprog(obj,A_eq=M,b_eq=[value for row,value in eq],bounds=(0,None))
 print(steps,len(indices),len(eq),out.status,-out.fun,flush=True)
 if out.x is not None:
  dens=[sum(out.x[var((0,mask))]*sum(mask>>i&1 for i,(x,y) in enumerate(cube_edges) if x.bit_count()==s)/[3,6,3][s] for mask,orb in orbits[0]) for s in range(3)]
  print('  rank densities',dens,flush=True)

for steps in (8,16,32):
 lp(steps)
