from itertools import permutations,combinations,product
from rigid import test
from numer import optimize
def E0(n,func=lambda x,y:x//3<y//3 or x//3==y//3 and (y-x)%3==1):
 E=set()
 for t in combinations(range(3*n),3):
  cols=[x%3 for x in t]
  if len(set(cols))==3:
   if len(set(func(x,y) for x,y in zip(t,t[1:]+t[:1])))==1:E.add(t)
  if len(set(cols))==2:
   a=next(x for x in t if cols.count(x%3)==1)
   if len(set(func(a,y) for y in t if y!=a))==2:E.add(t)
 return E
if __name__=='__main__':
 for n in range(2,9):
  E=E0(n)
  print(n,len(E),test(n,E,True),optimize(n,E,20,350)[0],flush=True)
