from fractions import Fraction as F
from math import gcd
with open("n5.out") as f:
 count=eq=low=0
 seen=set()
 for line in f:
  v=tuple(map(int,line.split()))
  s=next(f)
  g=next(f).strip()
  assert len(v)==5 and v[0]>0 and tuple(sorted(set(v)))==v and sum(v)<=100 and gcd(*v)==1
  assert v not in seen,v
  seen.add(v)
  count+=1
  a,b=map(int,g.split('/'))
  if a*6<b:print('strict',v,g,s.strip());low+=a*6<b
  if a*6==b:eq+=1
print('records',count,'strict',low,'tight',eq)
def all_count(B):
 q=[[0]*(B+1) for _ in range(6)]
 q[0][0]=1
 for x in range(1,B+1):
  for i in range(5,0,-1):
   for j in range(x,B+1):q[i][j]+=q[i-1][j-x]
 return sum(q[5])-sum(all_count(B//d)for d in range(2,B//15+1))
print('partition check',all_count(100));assert len(seen)==all_count(100)
