from fractions import Fraction as F
for w in [F(1,3),F(1,4),F(1,5),F(0)]:
 for k in range(22,28):
  mw=max([(sum(c/(F(51)-w-i) for c,i in zip(h,range(34,41))),h) for h in []],default=None)
  def comp(s,k):
   if k==1: yield [s];return
   for j in range(s+1):
    for t in comp(s-j,k-1):yield [j]+t
  # necessary number of vertices of degree 40 via upper chord between 34 and 39 and PW.
  for a in range(k+1):
   t0=F(2,55); t1=F(2,45); ta=F(2,43)
   u0=1/(F(17)-w);u1=1/(F(12)-w);ua=1/(F(11)-w)
   x=min(k-a,(1-a*ta-(k-a)*t0)/(t1-t0))
   if x>=0 and x*(u1-u0)+(k-a)*u0+ua*a>2:
    print(w,k,a,x)
    break
