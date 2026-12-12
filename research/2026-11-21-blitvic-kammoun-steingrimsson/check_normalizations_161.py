from math import factorial as f,comb,prod
from fractions import Fraction as Q
def seq(a,b,c,N):
 d=a+b+c
 T={0:1}; yield 1
 for j in range(1,N+1):
  U={}
  for p,x in T.items():
   q=p+a+c
   y=x*comb(p+a,a)
   for k in range(b+1):
    U[q+k]=U.get(q+k,0)+y*comb(b,k)*(-1)**k
    y*=q+k+1
  T=U
  yield sum(v*f(d*j+1)//f(p+1) for p,v in U.items())//f(b)**j
def test(q):
 n=len(q)//2
 A=[[q[i+j] for i in range(n)]for j in range(n)]
 for k in range(n):
  if A[k][k]<=0:return k
  for i in range(k+1,n):
   z=Q(A[i][k],A[k][k])
   for j in range(k+1,n): A[i][j]-=A[k][j]*z
 return n
for a,b,c in [(1,1,i) for i in [2,3,4,10,20,100]]+[(1,4,3),(2,2,3),(10,3,3),(3,4,10),(2,5,14),(10,11,3)]:
 d=a+b+c; M=list(seq(a,b,c,33)); T=[1]
 for n in range(1,len(M)):
  T.append(T[-1]*comb((a+c)*n+a,a)*comb((b+c)*n+b,b))
 vals=[]
 for mode in [0,1,-1,2]:
  q=[Q(m*(f(c*j+mode) if c*j+mode>=0 else 0),f(d*j+1)) if mode!=2 else Q(m,T[j-1]) for j,m in enumerate(M)]
  vals.append((mode,[test(q[k:]) for k in range(3)]))
 print(a,b,c,vals,flush=True)
