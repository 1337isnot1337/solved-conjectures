import numpy as np,math
from scipy.optimize import minimize
def k2(t,x):
 y=1-t-x;z=t+x
 p=np.array([x*y,x*z+y*y,y*z])
 q=t*np.array([y,z])
 M=np.array([[p@np.diag([2,1,2])@p,q@q],[p@np.diag([6,2,2])@p,q@np.diag([2,1])@q]])
 return M,p[1],q[1],p@np.diag([2,1,2])@np.r_[q,0]
def k1(t):
 s=(1-t)**2;u=t*t
 return np.array([[s,u],[2*s,u]]),1-t,t,t*(1-t)
def ratio(t,x):
 M,a,b,_=k2(t,(1-t)*x)
 r=np.linalg.eigvals(M).max()
 return math.log(r)-2*((1-t)*math.log(a)+t*math.log(b))-2
if __name__=="__main__":
 for t in np.arange(.05,1,.05):
    fh=max((ratio(t,i/100),i/100) for i in range(101))
    M,a,b,_=k1(t)
    print('%.2f'%t,round(math.log(max(np.linalg.eigvals(M)))-2*((1-t)*math.log(a)+t*math.log(b))-1,4),fh)

