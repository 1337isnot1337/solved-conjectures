from shadow import *
from fractions import Fraction as F
def test(d,k,R=1.75):
 p=d-k;V=C(d,p+1);U=C(d,p)
 cap=math.prod((k*R+i+1)/i for i in range(1,p+1))
 assert cap/U <= R**p
 for n in range(math.ceil(V*R),int(V*R*cap/U)+2):
  m=shadow(n,p+1)-1
  q=n/V*U/m;t=(n/V/R)**(1/p)
  if q>R or q>t or m/U<R:continue
  t=min(R,t)
  h=lambda z:z**(1-k)*(5**.5*z/(1+z))**d
  if min(h(q),h(t))<=n/V+1e-8:
   yield (d,k,n,m,round(m/U,4),round(q,4),round(n/V,4),round(h(q),4),round(h(t),4),round(t,4))
if __name__=='__main__':
 for d in range(5,14):
  for k in range(2,d-1):
   a=list(test(d,k))
   if a:print(d,k,len(a),a[:1],a[-1:],flush=True)
