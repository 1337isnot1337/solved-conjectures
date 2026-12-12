import numpy as np,scipy.optimize as so,warnings
warnings.filterwarnings("ignore")
c=np.sqrt(2)-1
def LP(s,a,verbose=False):
 A=[];b=[];ids=[]
 for k in range(5):
  for i in [*np.arange(0,12,.2),a,2*a]:
   if i==k==0: continue
   t=i/a if a>0 else i*1000
   A.append([k*(k-1),2*k*t,t*t])
   b.append((i*i if i<.5 else i-.25)*s+k*(1+s)-2-k*(k-1)*s)
   ids.append((k,i))
 ret=so.linprog([1,2,1],-np.array(A),-np.array(b),bounds=[(0,None),(None,None),(0,None)],options={'threads':1,'parallel':False})
 if verbose:print(s,a,ret.fun,ret.x,[(i,x) for i,x in zip(ids,-ret.ineqlin.marginals) if x>1e-6])
 return ret.fun
for a in [1.4,1.5,1.6]:LP(.67,a,True)
for s in [.2,.35,.5,.575,.6,.65,.7,.75,.8,.85,.9,.95,1]:
 best=999
 for a in np.arange(.05,3.01,.15):
  d=(LP(s,a)+s)/(2*c*(1+a))
  if d<best:best=d;u=a
 print(round(s,3),round(best,5),u, 'v',round((s-c*c)/(1-c*c),4), round((s-best)/(1-best),4),flush=True)
