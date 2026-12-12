from core import *
def matrix(n,a,g):
 # g(t) F(t(1−at))
 m=n+1
 T=[[P([1]) if not i and not j else P([]) for j in range(m)] for i in range(m)]
 for j in range(m):
  if j: 
   for i in range(m-j):T[i+j][j]=T[i+j-1][j-1]-a*T[i+j-2][j-1] if i else P([1])
  else:
   for i in range(m): T[i][j]=g[i] if i<len(g) else P([])
 return [[sum(T[i][k]*T[j][l]*B(k+l)(1+x) for k in range(i+1) for l in range(j+1)) for j in range(m)] for i in range(m)]
def check(M,kmax=3,verbose=True):
 from itertools import combinations
 for k in range(1,kmax+1):
  for A in combinations(range(len(M)),k):
   for B1 in combinations(range(len(M)),k):
    d=det([[M[i][j] for j in B1] for i in A])
    if min(d,default=0)<0:
     if verbose:print('fail',k,A,B1,d)
     return False
 return True
if __name__=='__main__':
 for a in [x+1,x,1,2+x,2+2*x]:
  M=matrix(7,a,[1,-2*a])
  print(a);print(*[r[:4] for r in M[:4]],sep='\n')
  check(M)
