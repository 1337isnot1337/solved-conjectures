from gra4 import *
a=[3,5,6]
G=[[(min(i,j),max(i,j)) for i in [u,15-u] for j in [v,15-v]] for u,v in combinations(a,2)]
def perm(i,s):return sum(b for a,b in zip(P,s) if a&i)
def ks():
 seen=set()
 for omit in itertools.product(*G):
  if tuple(sorted(omit)) in seen:continue
  for L in itertools.permutations(P):
   seen.add(tuple(sorted(tuple(sorted((perm(i,L),perm(j,L)))) for i,j in omit)))
  yield list(omit)
if __name__=='__main__':
 print(list(ks()))
 for omit in ks():
  print(omit,[(t, round(go({ij:maxg if ij not in omit and ij not in X else t if ij in omit else ming for ij in E}).x[-1],7)) for t in [.4286,.44,.45,.46,.47,.475,.48,.49,.5]])
 for omit in ks():
  sol=go({ij:maxg if ij not in omit and ij not in X else .454 if ij in omit else ming for ij in E})
  print(omit, sol.x[-1])
  for c,S in enumerate(C):
   print(S,[int(10000*math.sqrt(max(0,sol.x[K.index((i,c))]))) for i in S])
