from makeprobe import *
import math
def harmonics(N,T,x=0):
 q=N-x;K=64 if T=='M' else 80
 rad=.655
 b=mv(N,T,2,rad)
 if 2*q not in b or q in (64,80):return
 del b[2*q]
 # Largest high multiple could replace a nearly redundant arc around a top denominator.
 bad=[d for d in range(N-K//2+1,K+1)if math.gcd(d,K)==1 and 2*(K+d)<=3*N]
 maxmul=75
 if bad:
  defect=3*N-2*(K+min(bad))
  if defect>0:maxmul=min(maxmul,1+int(4*K*min(bad)/(q*defect)))
 for j in range(1+940//q,2*maxmul+1):
  if j*q%2:continue
  h=q*j
  if h in b:continue
  for off in ([.14] if j<22 else [0]):
   z=b.copy()
   z[h]=(.5*(j%2)+off/(N+.0001),.865)
   yield f'{N}{T}Z{q}h{j}',z
if __name__=='__main__':
 for x in range(2):
  for N in (69,86,87,71,70,73,88,72,89):
   T='M' if N<80 else 'V'
   for key,c in harmonics(N,T,x):run(key,N,c,bud=200)

