from exact import *
from flint import arb, acb, ctx
from math import pi, log
# arbitrary angle z = 1+re^it; m×m leading Hankel over acb. Bareiss via quotient-difference (Sylvester) O(m²)
def mags(m,e,r,theta):
 ctx.dps=5*m+10
 z=1+acb.exp_pi_i(acb(theta))*r
 L=[]
 for n in range(2*m-1):
  t=0
  for a in reversed(standard(n,e)):t=t*z+a
  L.append(t)
 M=[1]*(2*m+1)
 ans=[]
 for i in range(1,m+1):
  v=abs(L[0]).log();ans.append(float(v))
  if not v.is_finite():raise ValueError((i,e,r,theta,v))
  print(i,L[:3],M[:3])
  if i<m:M,L=L,[(L[j]*L[j+2]-L[j+1]**2)/M[j+2 if False else j+1] for j in range(len(L)-2)]
 return ans
if __name__=='__main__':
 from sys import argv
 m=int(argv[1]);
 for e in range(2):
  for r in map(int,argv[2:]):
   A=mags(m,e,r,0)
   for t in [1,0.5,0.25,0.125,0.0625]:
    B=mags(m,e,r,t)
    print(m,e,r,t,*[round((B[i-1]-A[i-1])/i**2,7) for i in [10,m//2,3*m//4,m]],flush=True)
