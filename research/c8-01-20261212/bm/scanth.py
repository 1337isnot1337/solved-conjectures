from core import *
from thresh import threshold
import sys,time
start=time.time()
m=int(sys.argv[1]);shift=int(sys.argv[2])
M=[[B(i+j+shift) for j in range(m)] for i in range(m)]
prev=P([1])
for k in range(m):
 d=M[k][k]
 if k>=1:
  z=d(1+x); c=[int(a) for a in z];l=z.degree()
  if k>=8:
   print(k+1,round(time.time()-start,2),threshold(z),flush=True)
  if min(c)<=0:
   print('found!',k,shift,[i for i,b in enumerate(c) if b<=0]);break
 for i in range(k+1,m):
  for j in range(i,m):
   M[i][j]=M[j][i]=(M[i][j]*d-M[i][k]*M[k][j])//prev
 prev=d
