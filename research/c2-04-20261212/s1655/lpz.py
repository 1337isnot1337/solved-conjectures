import numpy as np
from scipy.optimize import linprog
I=np.eye(10)
a,b,r,g=I[:3],I[3:6],I[6:9],I[9]
A,B,R=[sum(v) for v in (a,b,r)]
d=a+b+R-r
u={'nonneg'+str(i):(-I[i],0) for i in range(9)}
u.update({'d'+str(i):(x,8) for i,x in enumerate([A,B]+list(d))})
for i in range(3):
 for j,x in enumerate([a,b]):
  u['cut'+str(j)+str(i)]=(2*x[i]-sum(x)-d[i],-9)
u.update({'r1<0':(r[1]-r[0],0),'r1<2':(r[1]-r[2],0),'g<=a':(g-a[1],0),'g<=b':(g-b[1],0)})
z=g+R+a[0]-r[0]
def check(cost):
 res=linprog(-cost,*list(map(list,zip(*u.values()))),[A+B+R],[18],bounds=(None,None),options={'threads':1})
 print(-res.fun,res.x.round(5))
 print([(k,round(-m,5)) for k,m in zip(u,res.ineqlin.marginals) if abs(m)>1.e-8],-res.eqlin.marginals)
check(z)
