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
