from weightz import *
s.add(delta<8)
cuts(0)
def case(label,*cond):
 s.push();s.add(*cond);print(label,end=' ');out();s.pop()
i=0
a0,b0,r0=a[i],b[i],r[i]
cond=[b0>=a0,b0>r0]
case('violate H',*cond, a0+r0>=B)
case('violate k',*cond,a0+d[1]-b[1]>=9)
e=[a[k]+b[k]-2*r[k] for k in range(3)]
for label,g in [('e',e),('q-z',[If(a[k]>b[k],a[k],b[k])-r[k] for k in range(3)]),('a-r',[a[k]-r[k] for k in range(3)]),('z',[-r[k] for k in range(3)])]:
 case(label,*cond,*[g[0]>=z for z in g[1:]],Not(obs(0,0)))
case('slack potential',*cond,a0+d[1]-b[1]>=9,Not(obs(2,0)),Not(obs(2,1)))
