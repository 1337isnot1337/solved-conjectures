import itertools as it
def triangles(n,phase,d):
 for i,j,k in it.combinations(range(phase,n-1,2),3):
  for a,b,c in it.product([0,1],repeat=3):
   p={(i+a,j+1-b),(j+b,k+1-c),(i+1-a,k+c)}
   if min(y-x for x,y in p)>=d:yield p
for n in range(8,17):
 for p,q in it.product(*[triangles(n,phase,4) for phase in [0,1]]):
  if len(set(sum(list(p|q),())))==2*len(p|q):
   print(n,p,q);quit()
