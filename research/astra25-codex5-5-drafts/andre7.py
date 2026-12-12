import andre as A
from itertools import combinations
A.setup(7)
base=A.make(7,A.w,{1,A.minus(0,1)})
free=set(A.dir0)-set.union(*base)
print('free',free)
def make():
 candidates=[]
 for c in free:
  for s in list(A.F-{0}):
   if s>A.minus(0,s):continue
   D=A.make(7,c,{s,A.minus(0,s)})
   if all(not(x&y) for x,y in zip(D,base)):
    print('compatible',c,s)
    candidates.append((c,s,D))
 for c,d in combinations(candidates,2):
  if all(not(x&y) for x,y in zip(c[2],d[2])):
   print('triple',c,d)
make()
