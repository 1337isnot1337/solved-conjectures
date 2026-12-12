from core import *
from riord import check
def rmat(n,F,g):
 # F[t] formal polynomial, g list
 T=[[P([]) for i in range(n+1)] for j in range(n+1)]
 for k in range(n+1):
  for i in range(k,n+1):
   if k:T[i][k]=sum(F[j]*T[i-j][k-1] for j in range(1,min(i,len(F)-1)+1))
   elif i<len(g):T[i][k]=g[i]
 return [[sum(T[i][j]*B(k+j)(1+x) for j in range(i+1)) for k in range(n+1)] for i in range(n+1)]
for d in (x+1,1,x):
 F=[0,1,-(1+d),2*d,-d]
 for g in [[1],[i*z for i,z in enumerate(F)][1:],F[1:]]:
  k=rmat(10,F,g)
  print(d,g,check(k,2))
  if d==1+x:print(*[r[:4] for r in k[:4]],sep='\n')
