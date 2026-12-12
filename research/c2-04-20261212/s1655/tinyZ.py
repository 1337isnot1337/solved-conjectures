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
case('B>5',Or(r[0]>=L,2*r[0]>=B),b[1]>=2)
case('B>5 other',Or(r[0]>=L,2*r[0]>=B),B>=5)
case('r min without h',r[1]<=2,h(1)<=r[1])
case('B vs g',Or(r[0]>=L,2*r[0]>=B),a[1]<=b[1])
case('B A', Or(r[0]>=L,2*r[0]>=B), A<=B+1)
case('min Z',r[1]<=r[0],r[1]<=r[2],g(1)>=L)
case('all small',r[1]<=r[0],r[1]<=r[2],g(1)>=L,r[0]>=2)
