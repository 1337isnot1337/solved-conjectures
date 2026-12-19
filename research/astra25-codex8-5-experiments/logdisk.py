import math as m,random as r
r.seed(0)
for dist in (lambda:m.sqrt(r.random()),lambda:m.sqrt(-m.log(r.random())),lambda:r.random(),lambda:r.random()**2):
 s=0
 for _ in range(200000):
  a,b=dist(),dist()
  d=m.hypot(a-b,2*m.sqrt(a*b)*m.sin(r.random()*m.pi))
  if a+d<=1: t=m.pi
  else:t=m.acos(min(1,(a*a+d*d-1)/(2*a*d)))
  if t>0:s+=(2*m.log(2*m.sin(t/3))+m.log(2*m.sin(2*t/3)))/3
 print(s/200000)
