from core import *
from flint import fmpq_mat
from itertools import product
def mat(m,a,t=0,H=None):
 if H is None:H=[[Q(B(i+j+t)(x+1)) for j in range(m)] for i in range(m)]
 for j in range(1,m):
  inds=[(i,h) for i in range(j) for h in range(j-i+1) if h!=a[j]-a[i]]
  eqns=[(i,h if h<a[j]-a[i] else h+2*i+t) for i,h in inds]
  A=fmpq_mat([[H[i][l][d-h] if d>=h else 0 for l,h in inds] for i,d in eqns])
  b=fmpq_mat([[H[i][j][d]] for i,d in eqns])
  try: beta=A.solve(b)
  except ZeroDivisionError:return j,999
  for r,(i,h) in enumerate(inds):
   v=Q(x)**h*beta[r,0]
   for k in range(m):H[k][j]-=v*H[k][i]
   for k in range(m):H[j][k]-=v*H[i][k]
  for i in range(j):
   assert H[i][j].degree()<=a[j]-a[i]+2*i+t
   assert not any(H[i][j][k] for k in range(a[j]-a[i]))
  for d in range(-2*a[j],2*(j-a[j])+t+1):
   ix=[i for i in range(j+1) if -2*a[i]<=d<=2*(i-a[i])+t]
   T=fmpq_mat([[H[i][l][a[i]+a[l]+d] for l in ix] for i in ix])
   if T.det()<0:return j,d
 return m,0
if __name__=='__main__':
 for t in range(12):
  A=[[0]]
  for m in range(2,10):
   A=[b for v in A for b in [v+[v[-1]],v+[v[-1]+1]] if mat(m,b,t)[0]==m]
   if not A:break
  print(t,m,len(A),A[:3])
