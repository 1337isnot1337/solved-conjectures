from fractions import Fraction as Q
from math import comb
def test(m,t):
 u=Q(m-1,2);v=Q((m-1)*(m-2),6)
 h=lambda r: r*v+comb(r,2)*u*u
 l=lambda r:h(r)+2*r*v
 x=Q(t,m); y=Q(comb(t,2),m*m)
 a=1+x*(t-1)*u+y*h(t-2)
 b=t*u+x*h(t-1)
 c=h(t)
 if not c:return
 w=b-2*a/x
 if w<=0:return
 r=(a+x*w)*c/(b+w)**2
 bm=w/(b+w)
 p=t*m;k=t+1;n=p+1
 dj=(1+bm)/p;bj=(k-bm)/p
 if bm<=Q(1,n-k+1):return
 es=(l(t)/c-2*(t*u+x*l(t-1))/(b+w)+(x*(t-1)*u+y*l(t-2))/(a+x*w))/(t*comb(m,2))
 ed=(2*dj+2*bm/p-(m-1)*es)/((t-1)*m)
 if (m==4 and t==4) or (es>0 and m*ed>(m-1)*es):
  return m,t,w,bm,r,es,ed,m*ed-(m-1)*es
v=[a for m in range(2,43) for t in range(3,20) if (a:=test(m,t))]
print(len(v),test(4,4));print(*v[:4],sep='\n')
