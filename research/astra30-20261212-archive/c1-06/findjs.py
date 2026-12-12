from sat1 import *
def maximal(n,E):
 R=chain(n,E);seen=set()
 def rec(S):
  k=frozenset(S)
  if k in seen:return
  seen.add(k)
  for i,j in combinations(S,2):
   if R[1][i]&R[1][j]&S or j in R[1][i]:continue
   if any(R[1][x]&R[1][j]&S for x in R[1][i]&S):continue
   yield from rec(S-{i});yield from rec(S-{j});return
  yield k
 M=sorted(rec(set(range(n))),key=lambda z:-len(z))
 for t in M:
  if not any(t<u for u in M):yield t
if __name__=='__main__':
 for n,E in [(17,Xcase(False)),(14,Xcase()[:-3]),(19,Xcase(False)+path(7,17,16)+path(9,18,12))]:
  L=list(maximal(n,E));print(n,len(L),[sorted(set(range(n))-x) for x in L[:8]])

