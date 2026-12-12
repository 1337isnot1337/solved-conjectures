from core import *
from itertools import combinations
def tails(z,kind=1):
 v=list(map(int,z))
 if kind<0:v.reverse()
 for j in range(abs(kind)):
  for i in range(len(v)-2,-1,-1):v[i]+=v[i+1]
 if kind<0:v.reverse()
 return v
if __name__=='__main__':
 for m in range(2,9):
  for n in [0,1,2,5,15,50]:
   d=D(m,n)
   v=list(map(int,d))
   z=1
   while min(tails(d,z))<0 and z<100:z+=1
   neg=[i for i,t in enumerate(tails(d))if t<0]
   print(m,n,z,(neg[0],neg[-1]) if neg else (),min(tails(d))/(max(v)or 1),flush=True)
 for q in range(0,60):
  for k in range(0,q+1):
   v=tails(B(k)*B(q+2)-B(k+1)*B(q+1))
   if min(v)<0:print('2fail',k,q,[j for j,z in enumerate(v) if z<0][:4]);exit()
