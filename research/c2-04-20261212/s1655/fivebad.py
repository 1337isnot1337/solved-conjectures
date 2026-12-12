from cyclecover import *
L=list(reduce_fan())[25]
for k in [7,8,9,(7,8,9)]:
 z=L[k] if type(k)==int else tuple(sum(L[l][i] for l in k) for i in range(10))
 d,c=D(z)
 print(k)
 for e in [(0,4,7,1,5),(2,6),(3,8)]:
  v={}
  for state in I.product(range(2),repeat=len(e)):
   a=[d[E[u][state[i]],E[e[i-1]][1-state[i-1]]] for i,u in enumerate(e)]
   v[state]=sum(a)
  print(e,min(v.values()),min(v[t]+v[tuple(1-x for x in t)] for t in v)/2,[''.join(map(str,t)) for t in v if v[t]==min(v.values())][:7], [c[x][y] for x,y in zip(e,e[1:]+e[:1])])
