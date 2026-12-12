from core import *
from itertools import permutations,combinations_with_replacement
def vdb(b):
 m=len(b)
 K=sorted(set(b))
 counts=[b.count(j) for j in K]
 @lru_cache(None)
 def v(i,cols,nums):
  if not cols:return P([1])
  return sum((-1)**r*B(i+j+K[k])*v(i+1,cols[:r]+cols[r+1:],nums[:k]+(e-1,)+nums[k+1:]) for k,e in enumerate(nums) if e for r,j in enumerate(cols))
 return v(0,tuple(range(m)),tuple(counts))
if __name__=='__main__':
 for m in range(2,9):
  count=0;small=(100,)
  for b in combinations_with_replacement([0,1,2,3,7,20],m):
   if len(set(b))>3:continue
   f=vdb(b)(1+x);e=list(map(int,f))
   if min(e)<0:print(m,b,[i for i,z in enumerate(e) if z<0]);quit()
   count+=1
   n=len(e)-1;dips=[(e[i]/sum(e)*n**.5,b,i) for i in range(1,n//2+1) if e[i-1]>e[i]<=e[i+1]]
   if dips:small=min(small,*dips)
  print(m,count,small,flush=True)
