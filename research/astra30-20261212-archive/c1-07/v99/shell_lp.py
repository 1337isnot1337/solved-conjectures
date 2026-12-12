from shell24 import *
import numpy as np
from scipy.optimize import linprog, milp, Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from time import time
def test(s,integer=False,limit=60):
 a=seed(s)
 na=24
 A=np.array([[int(j in a[i]) for j in range(na)] for i in range(na)],dtype=int)
 Q=12*np.eye(na,dtype=int)+2-A-A@A
 eq=[(i,j) for i in range(na) for j in range(i,na) if Q[i,j]]
 idx={v:k for k,v in enumerate(eq)}
 b=[Q[p] for p in eq]
 b.append(75)
 def choices():
  for i in range(5):
   for S in combinations(range(5,21),3):yield(i,)+S
  for k in range(4):
   for W in combinations(range(21,24),k):
    for S in combinations(range(5,21),2):yield S+W
 Qinv=np.linalg.pinv(Q)
 rows=[];cols=[];can=[]
 fail=Counter()
 for y in choices():
  if any(Q[p]==0 for p in combinations(y,2)):continue
  if any(sum(i in a[j] for i in y)+(j in y)>2 for j in range(na)):continue
  if sum(Qinv[i,j] for i in y for j in y)>1.00000001:
   fail['l2']+=1;continue
  incid=[idx[(i,j)] for i in y for j in y if i<=j]+[len(eq)]
  cols.extend([len(can)]*len(incid));rows.extend(incid);can.append(y)
 M=coo_matrix(([1.]*len(rows),(rows,cols)),shape=(len(b),len(can))).tocsc()
 if integer:
  result=milp(np.zeros(len(can)),integrality=1,bounds=Bounds(0,2),constraints=LinearConstraint(M,b,b),options={'time_limit':limit,'threads':1})
 else:
  result=linprog(np.zeros(len(can)), A_eq=M,b_eq=b, method='highs',options={'time_limit':limit,'threads':1})
 if result.x is not None:
  assert np.max(abs(M@result.x-b))<1e-6
  if integer:
   import json
   open('shellsol-'+str(s)+'.json','w').write(json.dumps([t for t,x in zip(can,result.x) for _ in range(round(x))]))
 return len(can),fail,result.status
if __name__=='__main__':
 import sys
 R=reps()
 for arg in sys.argv[1:]:
  i=int(arg.strip('i'));t=time();print(i,R[i],test(R[i],arg.startswith('i'),3),time()-t,flush=True)
