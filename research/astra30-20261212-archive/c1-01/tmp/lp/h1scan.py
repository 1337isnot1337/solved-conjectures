from h1 import *
from contextlib import redirect_stdout
import io
rng=np.random.default_rng(123)
def fbase(la,M,C,T):
 r=.5+(.5-u)/la; e=2*r-1; b=u-la*(r-u);L=3*b-2*M
 k=la**2/T;d=2*M-1;v=T/la
 low=max(2*C,1/3+2*d-C);hi=1/3+C
 if k*r<L or 1-L<k*(1-r)+(T-k)*C/T or (2+k/T)*C>L+k*(1-r) or r>M-(M-L)*C/T:return None
 return low,hi
def sample(num):
 for i in range(num):
  l=rng.uniform(1.01,3.6); M=rng.uniform(.515,.572);r=.5+(.5-u)/l
  T=rng.uniform(l,(2*M-1)/(2*r-1))
  C=rng.uniform(2*M-1,.245)
  a=fbase(l,M,C,T)
  if not a:continue
  al=rng.uniform(*a)
  yield (l,M,T*(2*r-1)/(2*M-1),al,C)
if __name__=='__main__':
 c=0
 for k0,spec in enumerate(sample(300)):
  t=io.StringIO()
  with redirect_stdout(t):ans=eq1(*spec,flags='xcDAFzX')
  if ans is None:continue
  if ans.status==0:
   print('coarse',np.round(spec,6),flush=True)
   eq1(*spec,detail=True)
   c+=1
  if k0%10==0:print('i',k0,c,flush=True)
