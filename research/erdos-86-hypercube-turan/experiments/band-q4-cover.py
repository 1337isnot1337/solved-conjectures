import sys
import json
from pathlib import Path
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import verify_four_cube_obstruction as proof
from verify_three_rank_bound import cube_orbits

central = Path('band-q3-feasible-exact.json')
data=json.loads(central.read_text())
p={(r,m):float(Fraction(w)) for r,m,w in data['cube']}
raw=Path('band-q3-q4-cut-raw.json')
if raw.exists():
 alt=json.loads(raw.read_text())
 pa={(row[0],row[1]):alt['x'][row[2]] for row in alt['indices'] if row[0]!='m'}
else:
 pa=p

def make_columns(shift, negative, side):
 tables=[{member:rep for rep,orbit in cube_orbits(shift+b) for member in orbit} for b in (0,1)]
 placements=(proof.face_positions(3,0),proof.face_positions(3,1))
 base=proof.lift(negative,placements[side])
 columns=set()
 for other in tables[1-side]:
  other_base=base|proof.lift(other,placements[1-side])
  both=other&negative
  for flags,bad in proof.vertical_options(shift):
   if bad&both: continue
   mask=other_base|(flags<<24)
   shapes=((b,tables[b][proof.restrict(mask,positions)]) for b,positions in proof.FACES)
   columns.add(tuple(sorted(shapes)))
 return tables,columns
for shift in (-1,0):
 side=-shift
 negative=1982
 _,cols=make_columns(shift,negative,side)
 target=(side,negative)
 keys=sorted(set(item for col in cols for item in col if item!=target))
 lookup={k:j for j,k in enumerate(keys)}
 rows=[]; xs=[]; rhs=[]
 for i,col in enumerate(cols):
  rhs.append(-col.count(target))
  for key in col:
   if key!=target:
    rows.append(i); xs.append(lookup[key])
 A=coo_matrix((-np.ones(len(rows)),(rows,xs)),shape=(len(cols),len(keys))).tocsr()
 for label,law in [('ref',p),('alt',pa)]:
  vals=np.array([law.get((shift+b,m),0) for b,m in keys])
  out=linprog(vals+1e-8,A_ub=A,b_ub=rhs,bounds=(0,4))
  if out.x is None:
   print(shift,label,out.message,flush=True)
   continue
  y=np.maximum(np.ceil((out.x-1e-10)*10**6).astype(int),0)
  table={key:int(j) for key,j in zip(keys,y) if j}
  table[target]=-10**6
  assert min(sum(table.get(key,0) for key in col) for col in cols)>=0
  print(shift,label,len(cols),len(table),
        sum(law.get((shift+b,m),0)*v for (b,m),v in table.items())/10**6,flush=True)
  out={'shift':shift,'scale':10**6,'low':[[m,v] for (b,m),v in table.items() if b==0],
       'high':[[m,v] for (b,m),v in table.items() if b==1]}
  Path(f'band-q4-full-{shift}-{label}.json').write_text(json.dumps(out))
