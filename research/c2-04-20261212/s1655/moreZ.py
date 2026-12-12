from thirdZ import *
s.add(delta<8)
cuts()
M=a[0]-r[0]
s.add(*[M>=X[j]-r[j] for X in (a,b) for j in range(3)],M>0)
L=9-R-M
def case(label,*cond):
 s.push();s.add(*cond);print(label,end=' ');out();s.pop()
def g(v):return If(a[v]<b[v],a[v],b[v])
def h(v):return If(a[v]>b[v],a[v],b[v])
case('hiZ',r[0]>=L,r[0]*2+1<=R)
case('hiZ2',B<=2*r[0],r[0]*2+1<=R)
case('hiZ no a',Or(r[0]>=L,2*r[0]>=B),r[1]<=r[2],a[1]<=r[1])
case('hiZ no a all',Or(r[0]>=L,2*r[0]>=B),a[1]<=r[1])
case('hiZ b',Or(r[0]>=L,2*r[0]>=B),r[1]<=r[2],b[1]>=L)
case('hiZ b all',Or(r[0]>=L,2*r[0]>=B),b[1]>=L)
case('hiZ max',Or(r[0]>=L,2*r[0]>=B),A<=7)
case('hiZ total',Or(r[0]>=L,2*r[0]>=B),A<=R+2*M)
case('hiZ B',Or(r[0]>=L,2*r[0]>=B),B>=2*L+1)
