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
case('weakest',*[Or(h(i)<=r[i],g(i)>=L,r[i]>=L,B<=2*r[i],A<=2*r[i]) for i in range(3)])
case('threshold2',*[Or(h(i)<=r[i],g(i)>2,r[i]>2) for i in range(3)])
case('0bad', Not(good(0,0)),r[0]<=2)
case('0bad1small', Not(good(0,0)),r[1]<=r[2], h(1)<=r[1])
case('0bad1big', Not(good(0,0)),r[1]<=r[2],g(1)>=L)
case('0bad1max', Not(good(0,0)),r[1]<=r[2],Not(good(1,0)),Not(good(1,1)))
