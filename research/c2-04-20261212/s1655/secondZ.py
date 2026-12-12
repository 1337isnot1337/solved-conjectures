from weightz import *
s.add(delta<8)
cuts(0)
i=0
p,q,z=a[0],b[0],r[0]
s.add(*[p-z>=X[j]-r[j] for X in (a,b) for j in range(3)],p>z)
def case(label,*cond):
 s.push();s.add(*cond);print(label,end=' ');out();s.pop()
u=d[1]-b[1]-z;v=d[2]-b[2]-z
case('P+x high',p+z+u>=9)
case('P+x with cost',q<z,z+z+u>=9)
case('s+t low',z>=B/2)
case('after budget P pressure',B<=z+If(q>z,q,z))
case('high S',b[1]+If(q<z,z,z)>=9)
case('both P+UV',p+z+u>=9,p+z+v>=9)
case('pivot',q<z,z+z+u>=9,A<=B)
