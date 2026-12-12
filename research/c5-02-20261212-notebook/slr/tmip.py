from local import *
import numpy as np,json
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
def solve():
 states,byv,rows,freq=collect()
 # allow only TOP as an uncovered duty, pay for the top runner at phase +delta
 K=INT('TOP',N)
 rows={s:r for s,r in rows.items()if r[0]!=K}
 if K:rows[frozenset([states[B*K,0,Q]])]=(-1,-1,-1,-1)
 def simplify(rows,byv):
  rows=minimal(rows)
  cols=defaultdict(set)
  for h,s in enumerate(rows):
   for x in s:cols[x].add(h)
  good=set()
  for v,G in byv.items():
   used=[]
   for x in sorted(G,key=lambda x:-len(cols[x])):
    if cols[x] and not any(cols[x]<=cols[y]for y in used):good.add(x);used.append(x)
  byv={v:[x for x in G if x in good]for v,G in byv.items() if any(x in good for x in G)}
  rows={frozenset(s&good):r for s,r in rows.items()}
  return rows,byv
 for _ in range(3):rows,byv=simplify(rows,byv)
 sv={x:(v,a,b)for (v,a,b),x in states.items()};xr=[x for Y in byv.values()for x in Y];nr=len(xr);mp={x:i for i,x in enumerate(xr)}
 i=[];j=[];v=[];b=[]
 def add(S,c,z):
  for x in S:i.append(len(b));j.append(mp[x]);v.append(c)
  b.append(z)
 for S in byv.values():add(S,1,1)
 for S in rows:add(S,-1,-1)
 add(xr,1,len(A)-INT('GAIN',1))
 if INT('ODD',0):
  for d in A:
   if d>1 and gcd(d,B*L)==1:
    r=[x for x in xr if sv[x][0]%d==0];required=sum(k%d==0 for k in A)
    add(r,-1,-required)
 out=[]
 for t in range(INT('LIM',16)):
  a=coo_matrix((v,(i,j)),shape=(len(b),nr)).tocsr()
  obj=[int(bool(vv%B or aa or bb)) for x in xr for vv,aa,bb in [sv[x]]]
  res=linprog(np.array(obj)*INT('MIN',0),a,np.array(b),bounds=(0,1),integrality=1,method='highs',options={'threads':1,'time_limit':INT('TIME',30),'disp':False,'mip_rel_gap':1})
  print(K,t,len(rows),nr,res.message[:44],round(time.process_time(),3),file=sys.stderr,flush=True)
  if res.x is None:break
  selected=[x for x in xr if res.x[mp[x]]>.5];present={sv[x][0] for x in selected}
  absent=[k for k in A if B*k not in present]
  t=[sv[x]for x in selected if sv[x][0]%B or sv[x][0]>B*N or sv[x][1:]!=(0,0)]
  print(json.dumps([K,B,L,Q,absent,sorted(t)],separators=(',',':')),flush=True)
  subset=[x for x in xr if sv[x][0] in present]
  add(subset,1,len(present)-1)
if __name__=='__main__':solve()
