from ring import *
def fmt(p): return ','.join('abcdefghijk'[x]+ 'abcdefghijk'[y] for x,y in sorted(tuple(sorted(z)) for z in p))
def dihedrals(p):
 for q in [1,-1]:
  for r in range(11):
   yield fmt([[(q*x+r)%11 for x in v] for v in p])
ps={};ns={}
for k in (6,8,10):
 for sub in it.combinations(range(n),k):
  for p in noncross(sub):
   if max(map(len,p))>2:continue
   m=min(dihedrals(p))
   if m in ps:continue
   ps[m]=list(eqs(p));ns[m]=p
for m,g in ps.items():
 if g:
  p=ns[m];print(fmt(p),len(g),[tuple(i for i,b in t) for t in g][:3])
