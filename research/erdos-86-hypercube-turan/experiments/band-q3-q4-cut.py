import sys
import json
sys.path.insert(0, str(__import__("pathlib").Path(__file__).with_name("band-solver-deps")))
import clarabel
from fractions import Fraction
from scipy.linalg import qr
from pathlib import Path
from collections import defaultdict
from itertools import combinations, permutations
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, csc_matrix, eye, vstack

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
 eq_keys=[]
 def equal(terms,value,key=None):
  row=defaultdict(float)
  for variable,val in terms:
   if val:
    row[var(variable)]+=val
  eq.append((row,value))
  eq_keys.append(key)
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
     equal(terms,0,("root",r,rank,a,b))
 for r in range(-1,3):
  for qmask in range(16):
   terms=[]
   for sign,s,weight in [(1,r,0),(-1,r-1,1)]:
    for mask,orb in orbits[s]:
     c=sum(sum((m>>e&1)<<j for j,e in enumerate(edges))==qmask for m in orb for w,edges in cube_squares if w==weight)
     terms.append(((s,mask),sign*c/(3*len(orb))))
   equal(terms,0,("square",r,qmask))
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
 ps=[]
 for layer in range(3):
  for retain in range(2):
   tensor=np.zeros((16,16,len(indices)))
   for down in (0,1,2):
    r=layer-down
    for mask,orb in orbits[r]:
     for x,y in cube_edges:
      if x.bit_count()!=down or (mask>>edge_index[x,y])&1!=retain:
       continue
      i=(x^y).bit_length()-1
      flags=[]
      for axis in range(3):
       if axis==i:continue
       w=x^(1<<axis); z=y^(1<<axis)
       f=((mask>>edge_index[w,z])&1)+2*((mask>>edge_index[min(x,w),max(x,w)])&1)+4*((mask>>edge_index[min(y,z),max(y,z)])&1)
       f+=0 if x>>axis&1 else 8
       flags.append(f)
      f,g=flags
      norm=3*comb(2,down)
      if down!=1:
       norm*=2
      tensor[f,g,var((r,mask))]+=1/norm
      tensor[g,f,var((r,mask))]+=1/norm
   ps.append(tensor)
 # Drop flags with zero marginal plus one row of the structural equality kernel.
 rhs=np.array([rhs for row,rhs in eq])
 dense=M.toarray()
 _,B,piv=qr(dense.T,pivoting=True,mode='economic')
 rank=sum(abs(np.diag(B))>1e-8)
 eq_indices=sorted(piv[:rank])
 matrices=[M[eq_indices],-eye(len(indices))]
 constants=[rhs[eq_indices],np.zeros(len(indices))]
 cones=[clarabel.ZeroConeT(rank),clarabel.NonnegativeConeT(len(indices))]
 for shift in (-1,0):
  cut=json.loads(Path(f'band-q4-integer-{shift}.json').read_text())
  row=np.zeros(len(indices))
  for side,key in enumerate(('low','high')):
   table=dict(cut[key])
   for mask,orb in orbits[shift+side]:
    row[var((shift+side,mask))]=-table.get(mask,8)
  matrices.append(csr_matrix(row.reshape(1,-1)))
  constants.append(np.zeros(1))
  cones.append(clarabel.NonnegativeConeT(1))
 for tensor in ps:
  live=[i for i in range(16) if np.any(tensor[i,:,:])]
  print("live",live,flush=True)
  live=live[:-1]
  dim=len(live)
  if dim<1:
   continue
  # Clarabel expects upper-triangular column-major entries.
  rows=[]; const=[]
  for j,g in enumerate(live):
   for i,f in enumerate(live[:j+1]):
    rows.append(-tensor[f,g,:]*(1 if i==j else np.sqrt(2)))
    const.append(0.0)
  matrices.append(csr_matrix(np.array(rows)))
  constants.append(np.array(const))
  cones.append(clarabel.PSDTriangleConeT(dim))
 config=clarabel.DefaultSettings()
 config.verbose=False
 config.max_threads=1
 config.max_iter=100
 config.chordal_decomposition_enable=False
 solver=clarabel.DefaultSolver(csc_matrix((len(indices),len(indices))),obj,
   vstack(matrices,format="csc"),np.concatenate(constants),cones,config)
 out=solver.solve()
 X=np.asarray(out.x)
 print(out.status,float(-obj@X),float(max(abs(dense@X-rhs))),min(X),flush=True)
 if float(-obj@X)<2.01:
  return
 for tensor in ps:
  print('spectrum',np.linalg.eigvalsh(tensor@X).round(9).tolist(),flush=True)
 data={'steps':steps,'indices':[[*key,j] for key,j in indices.items()],
       'eq':[[list(row.items()),value] for row,value in eq], 'x':X.tolist()}
 Path("band-q3-q4-cut-raw.json").write_text(json.dumps(data))

lp(12)
