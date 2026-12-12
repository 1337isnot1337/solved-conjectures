from riord import *
def mat(N,a,g):
 v=[B(i)(x+1) for i in range(2*N+1)]
 T=[[P([])]*(N+1) for _ in range(N+1)]
 for j in range(N+1):
  if not j:
   for i in range(len(g)):T[i][j]=g[i]
  else:
   for i in range(j,N+1):T[i][j]=T[i-1][j-1]-(a*T[i-2][j-1] if i>1 else 0)
 return [[sum(T[j][k]*v[i+k] for k in range(j+1)) for j in range(N+1)] for i in range(N+1)]
for a in (x+1,x,1):
 for g in ([1],[1,-a],[1,-2*a]):
  v=mat(8,a,g)
  print(a,g,check(v,kmax=2))
