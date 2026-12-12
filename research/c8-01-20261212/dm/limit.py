from math import comb,factorial
from flint import arb,ctx
def limit(N,e,digits=220):
 ctx.dps=digits
 fac=[arb(factorial(i)) for i in range(4*N+1)]
 A=[comb(2*p,p)*comb(4*p,2*p)*(comb(2*p,p) if e else 1) for p in range(N+1)] # scaled x^4 -> 4x^4
 B=[1]
 R=[[0]]
 for p in range(1,N+1):
  B.append(-sum(B[k]*A[p-k] for k in range(p)))
  u=0;row=[]
  for i in range(2*p):
   if not i%2:u+=B[i//2]*A[p-i//2]
   row.append(u/(fac[2*i]*fac[4*p-2*i-1]))
  R.append(row)
 C=[[]]
 F=[arb(1)];D=[0]
 inv=[arb(1)/i for i in range(1,4*N+5)]
 for n in range(1,N+1):
  arr=R[n].copy()
  for p in range(1,n):
   for i in range(2*p):
    arr[i]-=R[p][i]*C[n-p][2*p-i-1]
  C.append([sum(arr[k]*inv[2*k+2*j+1] for k in range(2*n)) for j in range(2*(N-n))])
  D.append(sum(arr))
  F.append(sum(F[n-i]*D[i] for i in range(1,n+1))/(4*n))
  val=F[-1]*fac[4*n]
  print(n,e, float(F[n]*n*n/F[n-1]/4),val.str(7),float(val.rel_accuracy_bits()),flush=True)
  if val<0 or val.contains(0):break
 return F
if __name__=='__main__':
 from sys import argv
 for e in range(2):limit(int(argv[1]),e,int(argv[2]))
