import math
import numpy as np
import scipy.optimize as so
from scipy.special import softmax
def calc(t,show=False):
 p=softmax(t.reshape(3,3))
 r=p.sum(axis=1)
 c=p.sum(axis=0)
 X=(p*p).sum()-1/9
 R=(r*r+c*c).sum()-2/3
 H=(p*np.log(np.maximum(p,1e-100)*9)).sum()
 if X<1e-13:return 10
 def P():
    z=1-2*r[:,None]-2*c[None,:]+4*p
    return (9-3*sum((2*r-1)**4+(2*c-1)**4)+(z**4).sum())/16
 u=X-.56*R
 if show:print('d',H,'X',X,'R',R,'eps',u,'rate',math.log(P()/(20/27)**2)/H,'z',1-2*r[:,None]-2*c[None,:]+4*p);print(p)
 if case==0:return H/u if u>1e-12 else 7
 if case==1:return (math.exp(.625*H)-1)/u if u>1e-12 else 7
 if case==2:return -math.log(P()/(20/27)**2)/H
 if case==3:return (H/X,R)[0] if H>.22 else 7
rng=np.random.default_rng(887)
for case in range(3):
 vals=[]
 for i in range(16):
    p=rng.normal(size=9)
    aa=so.minimize(calc,p,method='BFGS',options={'maxiter':90,'gtol':1e-5})
    vals.append((aa.fun,i,aa.x))
 a,b,p=min(vals)
 print(case,a)
 calc(p,True)
