import pickle,math
from pathlib import Path
from poly import *
def get(n):
 p=Path(f'coef{n}.pkl')
 if p.is_file():return pickle.loads(p.read_bytes())
 lams=[l for l in parts(n) if l[0]>=len(l)]
 # avoid counting self-transposes twice
 vals={}
 P=[q for q in parts(n) if 1 not in q]
 B=[b for b in parts(n) if (n-len(b))%2==0]
 rows={q:[] for q in P}
 L=[]
 for l in lams:
  # restrict duplicates when length matches largest part
  m=tuple(sum(i>j for i in l) for j in range(l[0]))
  if m>l:continue
  k=1 if m==l else 2
  c=counts(l,(0,)*len(l),n)
  t=[k*chi(l,b) for b in B];L.append((c,t))
  counts.cache_clear()
 for q in P:
  c=[0]*len(B)
  for u,t in L:
   if (v:=u[q]):
    for i,w in enumerate(t):c[i]+=v*w
  vals[q]={tuple(j for j in b if j>1):F(v,z(b)) for b,v in zip(B,c) if v}
 p.write_bytes(pickle.dumps(vals))
 return vals
def prepare(K):
 out={():{():F(1)}}
 for i in range(2,K+1):
  v=get(i)
  out.update(v)
  print(i,len(v),sum(map(len,v.values())),flush=True)
 return out
if __name__=='__main__':
 import sys
 co=prepare(int(sys.argv[1]))
 print(all(coeff(q)==v for q,v in co.items() if q and sum(q)<12))
