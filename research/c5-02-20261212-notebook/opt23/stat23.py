from base import *
v=np.load('wide29.npy')
x=v[:D]; y=v[D:]
r=lambda e: float(x@lin(e))
f=lambda i:1.-2*Z(i)
h=lambda i,j:E(i,j)*f(i)*f(j)
T=lambda i,j,k:E(i,j)*E(j,k)
d=E(0,1);p=r(d)
print('p,d**2,cut balance',p,r(d*E(0,2)),r(f(0)*f(1)))
print('m,2,3,4,5',[round(r(np.prod([M(0,i) for i in range(1,k+1)],axis=0)),9) for k in range(1,6)])
for k in [4,5,6]:
 e=np.prod([E(i,(i+1)%k) for i in range(k)],axis=0)
 print('C',k,r(e),'ratio',r(e)/p**k,'edge del',r(e*M(0,1))/r(e),'chord corr',r(e*f(0)*f(2))/r(e))
 if k==5:
  s=sum(E(i,5) for i in range(k))
  print('C5 attachment', [r(e*(s==i))/r(e) for i in range(3)])
for e,name in [(E(0,1),'edge'),(1-E(0,1),'nonedge'),(M(0,1),'missed'),(d-M(0,1),'cut'),(1.-d,'nonedge')]:
 e2=e*E(2,3)
 flags=lambda i:1-E(0,i)-E(1,i)+E(0,i)*E(1,i)
 print(name,'c',r(e*f(0)*f(1))/r(e),'codeg',r(e*E(0,2)*E(1,2))/r(e),'dC',r(e2*flags(2)*flags(3))/r(e),'mC',r(e2*flags(2)*flags(3)*M(2,3))/r(e),
 'W(A,B)',r(e2*E(0,2)*E(1,3))/r(e),'qf',r(e*h(0,2)*h(1,3))/r(e))
c=T(0,1,2)*T(2,3,4)*E(4,0)
k=sum(E(i,5) for i in range(5))
l=sum(M(i,5) for i in range(5))
for u in range(3):
 print('C5del cond',u,[round(r(c*(k==u)*(l==v))/r(c),6) for v in range(3)])
print('K23 and K24',[r(np.prod([E(0,i)*E(1,i) for i in range(2,k+2)],0)) for k in (3,4)])
# list most probable graphs on 8
from plainfast import rep as reps
for i in np.argsort(-y)[:10]:
 g=int(reps[i]);print(i,round(y[i],4),' '.join(''.join(str(j) for j in range(8) if i!=j and g>>edgeid(i,j)&1) or '-' for i in range(8)))

