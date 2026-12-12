from weightz import *
def good(i,side):
 x,y,H=(a,b,B) if side==0 else (b,a,A)
 p=x[i];q=y[i];z=r[i]
 g=If(q>z,q,z)
 j,k=[v for v in range(3) if v!=i]
 return And(p>=q,p>z,z+g<H,*[g+d[l]-y[l]<9 for l in (j,k)])
def test(v=8):
 s.add(delta<v)
 for i in range(3):
  for k in range(2):s.add(Not(good(i,k)))
 for f in [0,Q(1,13)]:
  s.push();cuts(f);out();s.pop()
if __name__=='__main__': test()
