import numpy as np
import scipy.optimize as so
import warnings
warnings.filterwarnings('ignore')
k=3-2*np.sqrt(2);r=1-k
mu=.355;q=(1-mu)/2
g=lambda y:y-y%1*(1-y%1)
def menu(a):
 return [(u,v,w) for v in [np.ceil(a*2*q),a*2*q] for u in range(1,9) if mu*u+q*v<=a+1e-7 for w in range(4,25)]
def compare(a,n=301):
 u,v,w=np.array(menu(a)).T[:,:,None]
 e=a-mu*u-q*v
 def H(x): return a*(mu*g(u*x)/u+q*g(v*x)/v+e*g(w*x)/(w*w))
 D=k-2*a*e/w**2
 y=np.linspace(0,1,n)[None,:]
 c0=D+k*H(1)-mu*r*a/u
 c1=D+H(1)-r*a
 c2=D+k*H(1)+np.min(H(y)-r*a*y,axis=1)[:,None]
 C=np.hstack((c0,c1,c2))
 L=so.linprog([0,0,0,1],np.c_[C,-np.ones(len(C))],np.zeros(len(C)),A_eq=np.array([[1,1,1,0]]),b_eq=[1],bounds=[(0,None)]*3+[(None,None)],options=dict(threads=1,parallel=False))
 return L.fun,L.x[:3],[(j,t) for j,t in zip(menu(a),-L.ineqlin.marginals) if t>1e-4]
for a in [.6775,.7,.8,.89,.91,.92,1,1.2,1.4,1.55,1.6,1.7,1.8,2,2.5,3,4,6,8,10,15]:
 z,p,m=compare(a)
 print(a,round(z,5),np.round(p,3),[(u,float(v),w,round(float(t),3)) for (u,v,w),t in m],flush=True)
