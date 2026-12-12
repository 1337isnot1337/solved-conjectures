import residual
from residual import *
def extreme(r=0):
 for m in range(28,44):
  a=[]
  for z in bl:
   if len(z)>m:continue
   D=profile(z)[1]
   # For any missing point d=# existing marks disjoint; d<=10+p, p=full marked pairs
   d=sorted([sum(not t&b for b in z) for t in range(512)if t.bit_count()==3 and t not in z],reverse=True)[:m-len(z)]
   a.append(min(15*m-420, D+sum(d)+len(d)*(len(d)-1)//2, D+20*len(d)))
  print(m,max(a),min(a),len([v for v in a if v>max(a)-10]))
extreme()
