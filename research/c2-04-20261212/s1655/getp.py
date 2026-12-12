from cyclecover import *
from collections import defaultdict
def gather():
 ans=defaultdict(set)
 for k,L in enumerate(reduce_fan()):
  p=lpsetC(L,list(cycles(L,3))).x[:9*len(L)].reshape((len(L),9))
  for z,v in zip(L,p):
   j=rays.index(canon(z))
   rep=min(tuple(round(v[i-1],2) for i in g[1:]) for g in sym() if tuple(z[i] for i in g)==rays[j])
   ans[j].add(rep)
 for j,z in enumerate(rays):
  print(j,''.join(map(str,z)),len(ans[j]),sorted(ans[j])[:2],flush=True)
if __name__=='__main__':
 print('fan',len(fan()),len(list(reduce_fan())),flush=True)
 gather()
