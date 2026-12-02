from math import gcd
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np

numbers=json.loads(Path('band-q4-state-index.json').read_text())
data=json.loads(Path('band-q3-feasible-exact.json').read_text())
law={(r,mask):F(prob) for r,mask,prob in data['cube']}
columns=defaultdict(list)
for line in Path('band-q4-columns.tsv').read_text().splitlines():
 r,col,mask=map(int,line.split())
 columns[r].append((col.to_bytes(8,'big'),mask))
for r, cols in sorted(columns.items()):
 low=numbers[str(r)]; high=numbers[str(r+1)]
 K=len(low)+len(high)
 p=[4*law[r,m] for m in low]+[4*law[r+1,m] for m in high]
 rows=[]; c=[]; vals=[]
 for j,(ids,_) in enumerate(cols):
  for i,a in enumerate(ids):
   rows.append(j); c.append(a+(len(low) if i>=4 else 0)); vals.append(-1)
 A=coo_matrix((vals,(rows,c)),shape=(len(cols),K)).tocsr()
 o=linprog(np.array(list(map(float,p))), A_ub=A, b_ub=np.zeros(len(cols)),bounds=(-1,1))
 print(r,len(cols),o.status,o.fun,flush=True)
 if o.fun<-1e-8:
  y=[round(10**6*v) for v in o.x]
  best=min(sum(y[a+(len(low) if i>=4 else 0)] for i,a in enumerate(ids)) for ids,_ in cols)
  gap=sum(i*j for i,j in zip(y,p))-best
  assert gap<0
  print('exact separation', float(gap/10**6), 'bound',best,flush=True)
  Path(f'band-q4-separator-{r}.json').write_text(json.dumps({'shift':r,'scale':10**6,'low':[[m,v] for m,v in zip(low,y)],'high':[[m,v] for m,v in zip(high,y[len(low):])]}))
