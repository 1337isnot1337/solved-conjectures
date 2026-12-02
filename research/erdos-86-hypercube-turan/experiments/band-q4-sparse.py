from math import gcd
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix, hstack, vstack, eye, csr_matrix
import numpy as np

numbers=json.loads(Path('band-q4-state-index.json').read_text())
data=json.loads(Path('band-q3-feasible-exact.json').read_text())
law={(r,mask):F(prob) for r,mask,prob in data['cube']}
columns=defaultdict(list)
for line in Path('band-q4-columns.tsv').read_text().splitlines():
 r,col,mask=map(int,line.split())
 columns[r].append((col.to_bytes(8,'big'),mask))
for r, cols in sorted(columns.items()):
 if r not in (-1,0): continue
 low=numbers[str(r)]; high=numbers[str(r+1)]
 K=len(low)+len(high)
 p=[4*law[r,m] for m in low]+[4*law[r+1,m] for m in high]
 rows=[]; c=[]; vals=[]
 for j,(ids,_) in enumerate(cols):
  for i,a in enumerate(ids):
   rows.append(j); c.append(a+(len(low) if i>=4 else 0)); vals.append(-1)
 A=coo_matrix((vals,(rows,c)),shape=(len(cols),K)).tocsr()
 objective=np.ones(2*K)
 target=np.asarray(list(map(float,p)))
 P=csr_matrix(np.r_[target,-target].reshape(1,-1))
 R=vstack([hstack([A,-A]), hstack([eye(K),eye(K)]), P]).tocsr()
 rhs=np.r_[np.zeros(len(cols)),np.ones(K),-.05]
 o=milp(objective,integrality=np.ones(2*K),bounds=Bounds(0,1),
  constraints=LinearConstraint(R,-np.inf,rhs),options={"time_limit":10})
 if o.x is None:
  print(r,o.message,flush=True)
  continue
 y=list(map(int,np.rint(o.x[:K]-o.x[K:])))
 best=min(sum(y[a+(len(low) if i>=4 else 0)] for i,a in enumerate(ids)) for ids,_ in cols)
 gap=sum(i*j for i,j in zip(y,p))-best
 print(r,len(cols),o.status,o.fun,gap,'bound',best,flush=True)
 if gap<0 and best>=0:
  out={'shift':r,'low':[[m,v] for m,v in zip(low,y) if v],'high':[[m,v] for m,v in zip(high,y[len(low):]) if v]}
  Path(f'band-q4-sparse-{r}.json').write_text(json.dumps(out))
