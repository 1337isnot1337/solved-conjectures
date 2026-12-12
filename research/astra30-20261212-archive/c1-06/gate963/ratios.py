import math
def psi(t):
 if t<2:return t/2
 k=int(math.log2(t))
 return k-1+t/2**k
def lp(b,cut,typ,mx=3000):
 g=1-b
 s=0
 for n in range(2,mx):
  l=1/n;h=1/(n-1);a=1 if n>cut else 0
  if a:
   lam=cut
   if typ==0:
    m=(1-2**(-lam))/(1-2**(-lam*l))
    # log X <= log E, truncated <= affine tangent uniformly at t >= exp(1)
    t=(m-2*b*2**(-lam))/g; k=max(t,math.e)
    z=math.log2(k)+(t/k-1)/math.log(2)
   else:
    m=sum(2.**(-math.floor(lam*j/n)) for j in range(n))
    z=psi((m-2*b*2**(-lam))/g)
  else:z=psi((n-2*b)/g)
  s+=(h-l)*z
 return s+0.0048
for b in [0,.3,.5]:
 for cut in (1,2,3,4,5,6,8,10):
  print(b,cut,round(lp(b,cut,0),6),round(lp(b,cut,1,800),6))
