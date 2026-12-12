from core import *
from riord import check
from itertools import product
def gramm(n,a=2,b=1,c=2,h=2,A=0,Bb=0,C=0,t=0,split=0):
 # map q0=1 q1=T-D, q2=(T-a)q1-h*b q0; others recurrence
 p=2*n+2
 M=[[B(i+j+t)(1+x) for j in range(p)] for i in range(p)]
 def tr(M):
  T=[]
  for row in M:
   H=[P([1]),P([0,1])]
   f=[P([1])]
   a1=[row[0],row[1]-(c*x+C)*row[0]]
   v=row
   w=[v1-(c*x+C)*v0 for v0,v1 in zip(v,v[1:])]
   for j in range(1,n):
    v,w=w,[v1-(a*x+A)*v0-(h if j==1 else 1)*(b*x*x+Bb)*v2 for v0,v1,v2 in zip(w,w[1:],v)]
    a1.append(w[0])
   T.append(a1)
  return list(zip(*T))
 T=tr(M)
 return [row[:n+1] for row in (tr(T) if not split else list(zip(*T)))[:n+1]]
if __name__=='__main__':
 for c,h in [(2,2),(1,1),(2,1),(0,1),(1,2)]:
  for split in [0,1]:
   G=gramm(12,c=c,h=h,split=split)
   print(c,h,split,G[0][:6])
   check(G,2)
