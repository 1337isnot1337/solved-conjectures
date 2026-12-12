exec(open('zone.py').read().split("for h in (0,1):")[0])
from itertools import groupby
for i in [3900,3901,3915,3937,3951,3999]:
 t=p[i];m=min(i,t)
 if t>i:
  mask=[(j,p[j] in adj[i])for j in range(i%2 or 2,i,2)if p[j]>j]
  print("L",i,t,' '.join(('%s%d-%d'%('+'if c else '-',z[0][0],z[-1][0])) for c,g in groupby(mask,key=lambda z:z[1])if len(z:=list(g))>3))
 else:
  mask=[(j,j in adj[i])for j in range(t,len(p),2)if j in p and p[j]>j and j<3.6*t]
  print("H",i,t,' '.join(('%s%d-%d'%('+'if c else '-',z[0][0],z[-1][0])) for c,g in groupby(mask,key=lambda z:z[1])if len(z:=list(g))>3))
