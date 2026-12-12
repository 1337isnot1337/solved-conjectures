import sys
sys.path.insert(0,"zlibs")
from z3 import *
s=Solver()
a,b,r=(Reals(c+'0 '+c+'1 '+c+'2') for c in 'abr')
A,B,R=map(sum,[a,b,r])
d=[a[i]+b[i]+R-r[i] for i in range(3)]
W=list(a+b+r)
s.add(A+B+R==18,*[v>=0 for v in W])
delta=Real('delta')
s.add(*[v<=delta for v in [A,B]+d])
def cuts(f=0):
 for i in range(3):
  for w,X in [(a,A),(b,B)]:
   s.add(w[i]>0,X+d[i]-2*w[i]>=9+f*w[i])
  s.add(Or(r[i]==0, sum(d)-d[i]-2*r[i]>=9+f*r[i]))
def obs(i,side):
 x,y,H=(a,b,B) if side==0 else (b,a,A)
 p=x[i];q=y[i];z=r[i]
 j,k=[v for v in range(3) if v!=i]
 return And(q>=p, q>z,p+z<H,*[z+y[l]<9 for l in (j,k)],
     *[p+z+d[l]-y[l]-z<9 for l in (j,k)])
def out():
 result=s.check();print(result)
 if result==sat:
  m=s.model()
  def val(v):
   f=m.eval(v)
   if is_rational_value(f): return round(float(f.as_fraction()),6)
   return f
  print('d:',[val(o) for o in [A,B]+d], 'a,b,r:',[val(o) for o in W])
  for i in range(3):
   u,v=(a,b) if val(a[i])<=val(b[i]) else (b,a)
   print(i,'max-z',val(v[i]-r[i]),'other slacks', [val(9-u[i]-d[l]+v[l]) for l in range(3) if l!=i], 's-t',val(sum(v)-u[i]-r[i]))
if __name__=='__main__':
 s.add(delta<8)
 for i in range(3):
  for k in range(2):s.add(Not(obs(i,k)))
 for f in [0,Q(1,13)]:
  s.push();cuts(f);out();s.pop()
