from fractions import Fraction as Q
from math import comb
def test(m,t,q):
 u=Q(m-q,q+1);v=u*Q(m-q-1,q+2)
 h=lambda r:r*v+comb(r,2)*u*u
 l=lambda r:r*v
 R=Q(q,m-q+1);D=R*Q(q-1,m-q+2)
 x=t*R;y=comb(t,2)*R**2
 a=1+x*(t-1)*u+y*h(t-2)+t*D*h(t-1)
 b=t*u+x*h(t-1)
 c=h(t)
 if not c:return
 w=b-2*a/x
 if w<=0:return
 r=(a+x*w)*c/(b+w)**2
 bm=w/(b+w)
 p=t*m;k=t*q+1;n=p+1
 dj=(1+bm)/p;bj=(k-bm)/p
 if bm<=Q(1,n-k+1):return
 es=(l(t)/c-2*x*(h(t-1)+l(t-1))/(b+w)+(x*(t-1)*u+y*(2*h(t-2)+l(t-2))+t*D*(3*h(t-1)+l(t-1))+x*w)/(a+x*w))/(t*comb(m,2))
 ed=(2*dj+2*bm/p-(m-1)*es)/((t-1)*m)
 xx=c*x/b
 if (es>0 and m*ed>(m-1)*es):
  return m,t,q,w,bm,r,es,ed,m*ed-(m-1)*es,xx
a=[z for m in range(2,33) for q in range(1,m) for t in range(3,16) if (z:=test(m,t,q))]
print(len(a));print(*a[:4],sep='\n')
print('max',max(a,key=lambda t:t[-1]) if a else 'none')
