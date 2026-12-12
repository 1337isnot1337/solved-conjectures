import numpy as np
from scipy.optimize import linprog
W=np.array([0]+list(range(36,61,4)))
t=99-2*W
h=(t*t-14*t-99)//2
K=[np.ones(8),t.astype(float)]
for i in range(1,99):
 K.append((t*K[-1]-(100-i)*K[-2])/(i+1))
def lp(d,E=(),G=(),obj=None):
 M=2**d
 a,b=zip(*[(k/max(abs(k)),v/max(abs(k))) for k,v in [(K[0],1)]+list(E)])
 l,r=zip(*[(k/max(abs(k)),v/max(abs(k))) for k,v in [(k,0)for k in K[1:50]]+[(K[5],20790),(h,0),(t*h,0),(h*h,4*4158-18*120)]+list(G)])
 o=(np.zeros(8)if obj is None else obj)
 res=linprog(o,A_ub=-np.array(l),b_ub=-np.array(r),A_eq=a,b_eq=b,bounds=[(1/M,1/M)]+[(0,None)]*7,method='highs')
 if not res.success:print('infeasible',d);return None
 p=res.x;print('counts',np.round(p*M,2),'n0 D0 nD D2',np.round([p@t,p@h,p@(h*t),p@(h*h)],3),'b',np.round(np.array(K[1:6])@p,2));return p
if __name__=='__main__':
 for d in (11,10):
  for eq in ([],[(t,0),(h,0)],[(t,0),(h,0),(t*h,0)]):
   for obj in (t*h,-h**2,-h,-t):
    lp(d,E=eq,obj=obj)
