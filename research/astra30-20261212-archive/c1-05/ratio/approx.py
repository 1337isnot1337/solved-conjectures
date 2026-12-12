import numpy as np,itertools
from math import comb,sqrt
import scipy.optimize as opt
def tab(q):
 T=[]
 for a,b in itertools.combinations_with_replacement(range(1,q+1),2):
  for d in range(max(1,a+b-q),min(a,b)+1):
   if a==b==d:continue
   z=comb(a,2)*comb(b,2)*(q-a)*(q-b)
   h=(comb(d,2)*(q-a-b+d)+d*(a-d)*(b-d))/sqrt(z) if z else 0
   T.append(((a,b,d),d/sqrt(a*b),h))
 return T
q=8; T=tab(q)
for target in [.3019,.301,.300,.299,.295,.29]:
 def test(X):
  th=np.r_[0,0,X[:-1],0]
  v=np.cos(th);w=np.sin(th)
  return np.array([h*v[a]*v[b]+k*w[a]*w[b]-(target if (a,b,d) in [(3,3,1),(3,4,1)] else X[-1]) for (a,b,d),h,k in T])
 init=np.arccos(np.sqrt([.63,.5293,.4838,.59,.67,.75,.25]))
 init[-1]=.3
 s=opt.minimize(lambda z:-z[-1],init,method='SLSQP',constraints=[{'type':'ineq','fun':test}],options={'ftol':1.e-11,'maxiter':500})
 print(target,s.success,-s.fun,np.round(np.cos(s.x[:-1])**2,5),[(a,b,d) for ((a,b,d),_,_),m in zip(T,test(s.x)) if m<.00001])
