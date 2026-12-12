import numpy as np
from scipy.optimize import linprog
def test(k=4,p=.29,r=.64,t=.26,n=201,d=23):
 X=np.linspace(-1.,1.,n)
 M=[np.ones(n),X]
 for i in range(1,d):M.append(((2*i+k-2)*X*M[-1]-i*M[-2])/(i+k-2))
 A,C,H=np.eye(3*n).reshape(3,n,-1) if False else (None,None,None)
 E=np.ones(n)
 O=np.zeros(n)
 a=lambda g:np.r_[g,g,O] # all
 c=lambda g:np.r_[g/p,O,O]
 h=lambda g:np.r_[O,O,g/p]
 gamma=1-.16/p
 eq=[a(E),a(X),a(X*X),c(E),c(X),h(E),h(X)]
 b=[1.,0.,1./k,1.,-r,1.,r*r]
 sky=[c(-np.arcsin(X)*2/np.pi)-gamma*a(E)]
 for i,v in enumerate(M[2:]):
  sky.extend([-a(v),-c(v)-r*a(E)+(1+r)*a(v),c(v)-t*a(E)-(1-t)*a(v),a(v)-h(v),h(v)-(t-r)*c(v)-r*t*a(E)-(1-t)*(1+r)*a(v)])
  # for any poly q, <q,P²q> >=2z<q,Pq>-z² and center
  for z in np.linspace(-.5,.2,5):sky.append(2*z*c(v)-h(v)-z*z*a(E)+(1-z)**2*a(v))
 U=np.array(sky)
 D=np.eye(n)
 z=np.c_[D*0.,-D,D]
 B=np.vstack([U[1:],z])
 v=linprog(U[0],A_eq=np.stack(eq),b_eq=b,A_ub=B,b_ub=np.zeros(len(B)),method='highs-ds',options={'threads':1})
 if not v.success:return -1.
 return v.fun
if __name__=="__main__":
 import warnings
 warnings.filterwarnings("ignore")
 for k in (2,3,4,5,6):
  for t in (.23,.30,.45):
   q=[round(test(k,.29,r,t,117,20),5) for r in (.55,.58,.6,.62,.63,.64,.644,.648)]
   print(k,t,q,flush=True)

