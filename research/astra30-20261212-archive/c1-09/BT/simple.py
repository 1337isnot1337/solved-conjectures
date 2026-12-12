from local import *
from scipy.optimize import milp,LinearConstraint,Bounds
def simplify(F):
 B,U=matrix(F)
 # variables w_ac >=0, z_ab<=w_ac+w_bc, z_aa=0. objective positive diagonal minus total cost
 a,b,c=U.T;n=len(a)
 m=np.zeros((n+2,72),int)
 m[np.arange(n),a*6+c]+=1
 m[np.arange(n),b*6+c]+=1
 m[np.arange(n),36+a*6+b]=-1
 m[-2,:36]=-1;m[-2,36:]=np.triu(np.ones((6,6),int),1).ravel()
 m[-1,:36]=diag[:36]
 low=np.zeros(n+2);low[-1]=1
 for v in range(1,8):
  cap=np.ones(72)*v;cap[36:]*=2*np.triu(np.ones((6,6)),1).ravel()
  cost=np.r_[np.ones(36),np.zeros(36)]
  r=milp(cost,integrality=1,bounds=Bounds(0.,cap),constraints=LinearConstraint(m,low,np.inf),options={'threads':1,'time_limit':4})
  if r.x is None:continue
  t=np.rint(r.x).astype(int)
  assert min(m@t-low)>=0
  w=t[:36].reshape(6,6)
  val=sum(min(w[i,c]+w[j,c]for c in C if len({i,j,c})<3 or (1<<i|1<<j|1<<c) in F) for i,j in it.combinations(C,2))
  print(' '.join(map(digits,F)),':',' '.join(''.join(map(str,g))for g in w), ':',val,w.sum(),w.trace(),flush=True)
  return
 print('ERROR')
for line in open('local-certs.txt'):
 F=tuple(sum(1<<int(i)for i in t)for t in line.split(':')[0].split()); simplify(F)
