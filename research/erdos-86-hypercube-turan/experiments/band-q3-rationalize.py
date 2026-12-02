import json
from fractions import Fraction as F
from pathlib import Path

data=json.loads(Path('band-q3-feasible-raw.json').read_text())
x=data['x']
active={i for i,value in enumerate(x) if value>1e-8}
print('support',len(active),flush=True)
rows=[({j:F(v).limit_denominator(10**6) for j,v in row if j in active and abs(v)>1e-13},F(b)) for row,b in data['eq']]
pivots=[]
for col in sorted(active,key=lambda i:-x[i]):
 k=len(pivots)
 chosen=next((r for r in range(k,len(rows)) if rows[r][0].get(col)),None)
 if chosen is None:
  continue
 rows[k],rows[chosen]=rows[chosen],rows[k]
 row,b=rows[k]
 factor=row[col]
 row={j:v/factor for j,v in row.items()}
 b/=factor
 rows[k]=(row,b)
 for r,(old,rhs) in enumerate(rows):
  if r==k or not (c:=old.get(col)): continue
  rhs-=c*b
  for j,v in row.items():
   if val:=old.get(j,0)-c*v:
    old[j]=val
   else:
    old.pop(j,None)
  rows[r]=(old,rhs)
 pivots.append(col)
for row,b in rows[len(pivots):]:
 assert not row and b==0,(row,b)
exact={j:F(round(x[j]*10**14),10**14) for j in active-set(pivots)}
for col,(row,b) in zip(pivots,rows):
 exact[col]=b-sum(v*exact[j] for j,v in row.items() if j!=col)
assert min(exact.values())>=0
for row,b in data['eq']:
 assert sum(F(v).limit_denominator(10**6)*exact.get(j,0) for j,v in row)==F(b)
print('max change',max(abs(float(exact.get(j,0))-v) for j,v in enumerate(x)),flush=True)
result={'mesh':data['steps'],'cube':[],'vertex':[]}
for key in data['indices']:
 if key[0]=='m':
  _,w,atom,j=key
  if j not in exact or exact[j]==0: continue
  z=data['steps']
  P=list(range(z+1)) if 0<=w-1<3 else [0]
  Q=list(range(z+1)) if 0<=w<3 else [0]
  a,b=[(a,b) for a in P for b in Q][atom]
  result['vertex'].append([w,a,b,str(exact[j])])
 else:
  shift,mask,j=key
  if j in exact and exact[j]:
   result['cube'].append([shift,mask,str(exact[j])])
Path('band-q3-feasible-exact.json').write_text(json.dumps(result))
print({key:len(v) for key,v in result.items() if isinstance(v,list)},flush=True)
