from ratio import *
from operator import itemgetter
def meet(L):
 cores=set(frozenset(perm(x,p)for x in parse(c))for c in Cores for p in perms)
 allC=[]
 for i,(X,m) in enumerate(orbits()):
  small=[sum(1<<X.index(t) for t in G) for G in cores if G.issubset(X)]
  b={g for g in range(1024) if not any(g&t==t for t in small)}
  mx=[g for g in b if all((g|1<<a)not in b for a in range(10) if g>>a&1==0)]
  dct=co.defaultdict(set)
  for t,h,k,p in L:
   A=sum(1<<a for a,x in enumerate(X) if h[x]>0)
   wt=sum(h[x]for x in X)
   if wt*6<=t*5:dct[A].add(k)
  bsy=[{k for A in dct if not A&g for k in dct[A]}for g in mx]
  print(i,len(small),len(mx),len(dct),min(map(len,bsy)),[len([1 for j in bsy if k in j])for k in range(7)])
  allC+=bsy
 for s in range(1,8):
  Y=[t for t in it.combinations(range(7),s) if all(set(t)&u for u in allC)]
  if Y:print('min',Y);break
for l in open('robust.log'):
 tr,w=get(l);print(tr,*['%s=%d'%(digits(t),s) for t,s in w.items() if s])
meet(cv())
