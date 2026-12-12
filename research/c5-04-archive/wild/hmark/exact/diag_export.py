from diagonal import *
import numpy as np
from scipy.optimize import linprog
import json
def make(T):
 f=data(T)
 names=sorted({role(T,e) for e in PAIRS})
 c=Counter(role(T,e) for e in PAIRS)
 u={}
 for d,k in f.items():
  fields=tuple(sorted(role(T,e)for e in combinations(d,2)))
  u[fields]=max(u.get(fields,0),k)
 A=np.array([[x.count(key)for key in names]for x in u])
 w=np.array([3*c[key]for key in names])
 b=np.array(list(map(float,u.values())))*1.e14
 out=linprog(w,A_ub=-A,b_ub=-b,bounds=(None,None),method='highs',options={'threads':1})
 if not out.success:raise ValueError(out.message)
 v=(np.ceil(out.x)+1).astype(np.int64).tolist()
 print(T,len(names),len(A),v,flush=True)
 return v
p=[make(t)for t in TRIPLES]
print("k0",float(kernel(signature()))*39,"k1",[float(kernel(signature(T)))*39 for T in TRIPLES])
print('diag',list(map(float,diagonal(p))),flush=True)
with open("diag.json","w")as f:json.dump(p,f,separators=(',',':'))
