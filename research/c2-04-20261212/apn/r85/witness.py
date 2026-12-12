from collections import Counter
from functools import lru_cache

def run(n,modulus):
 q=1<<n
 def mul(x,y):
  z=0
  while y:
   if y&1:z^=x
   x<<=1
   if x&q:x^=modulus
   y>>=1
  return z
 m=[list(map(lambda y:mul(x,y),range(q))) for x in range(q)]
 assert all(len(set(r))==q for r in m[1:])
 inv=[0]+[r.index(1)for r in m[1:]]
 def trace(x):
  z=0
  for j in range(n):
   z^=x;x=m[x][x]
  assert z<=1
  return z
 signs=[(-1)**trace(x)for x in range(q)]
 klo=[sum(signs[inv[x]^m[v][x]]for x in range(1,q))for v in range(1,q)]
 M=max(map(abs,klo)); b=(q-5-M+5)//6
 print('n=',n,'M=',M,'ell=',b)
 pairs=[{}for _ in range(q)]
 for i in range(q):
  for j in range(i):
   s=i^j;t=inv[i]^inv[j]
   assert t not in pairs[s]
   pairs[s][t]=i,j
 def triples(x,y):
  assert y!=inv[x]
  out=[]
  for z in range(q):
   if z==x: continue
   support=pairs[x^z].get(y^inv[z])
   if support:
    a,c=support
    if z<c:out.append((z,c,a))
  assert len(set(sum(out,())))==3*len(out)
  return out
 nonzero={y:triples(1,y)for y in range(q) if y!=1}
 z=triples(0,1)
 print('zero',len(z),'all',Counter(map(len,nonzero.values())))
 assert min(map(len,nonzero.values()))>=b
 assert len(z)>b
 ok=[y for y,u in nonzero.items() if len(u)==b]
 print('allowed',ok[:22],len(ok))
 if not ok:return
 from itertools import product
 @lru_cache(None)
 def data(x,g):
  t=nonzero[g]
  mask=sum(1<<m[x][a]for a in sum(t,())if a)
  blocks=[sum(1<<m[x][a]for a in row if a)for row in t]
  return mask,blocks
 pair=Counter()
 solutions=[]
 for g in ok:
  mask,t=data(1,g)
  options=[]
  for triple in nonzero[g]:
   group=[]
   for x in triple:
    if not x:continue
    for h in ok:
     allow,rows=data(x,h)
     if not allow&2: continue
     if not all(a&(allow|(1<<x)) for a in t):continue
     if False:continue
     group.append((x,h))
   options.append(group)
  if g==ok[0]: print("least",sorted((len(a),t,a)for a,t in zip(options,nonzero[g]))[:2])
  pair.update([min(map(len,options))])
  if not all(options):continue
  print('need search',g,[len(o)for o in options][:18])
  solutions.append((g,options))
 print('candidate minima',pair)
for n,p in [(3,0xB),(5,0x25),(7,0x83),(9,0x211)]:run(n,p)
