from collections import Counter
from math import gcd
cases=pairs=deltaops=0
for t in range(1,18):
 for x in range(t+1,130):
  for L in range(x,x+t):
   for delta in range((-x)%t,min(6*t,L-t)+1,t):
    cases+=1
    used=set()
    for u in range(L-t,x):
     pairs+=1
     v=u+t-x
     w=u%t
     assert 0<=v<t and 0<=u<L and (w+delta)%t==v and w+delta<L
     if delta:deltaops+=1
     for side,lo,hi in [(0,w,u),(1,v,w+delta)]:
      assert 0<=lo<=hi<L and lo%t==hi%t
      for a in range(lo,hi,t):
       assert (side,a) not in used
       used.add((side,a))
print('parameters',cases,'pairs',pairs,'positive-delta comparisons',deltaops)
cases=pairs=0
for t in range(2,33):
 for m in range(2,8):
  for step in range(-t,t+1):
   if abs(step)*m>=t:continue
   x=m*(t+step)
   if x<=t:continue
   for L in range(max(x+(t+1)//2,2*t),x+t):
    cases+=1
    for u in range(L-t,x):
     pairs+=1
     a=u+t-x
     for shift in ([t]+[step]*m+[t]*(m-2)):
      a+=shift
      assert 0<=a<L
     assert a==u
print('near parameters',cases,'pairs',pairs)
