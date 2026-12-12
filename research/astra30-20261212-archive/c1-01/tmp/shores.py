import numpy as np,math,warnings
from scipy.optimize import linprog,OptimizeWarning
warnings.simplefilter('ignore',category=OptimizeWarning)
Y=1.4638772269613257
def grid(n):return np.linspace(-1,1,n*2+1)
def matrices(n,d,p):
 a=grid(n);c=1-np.arange(n+1)/n
 sg=np.where(np.abs(a[None,:])>c[:,None]+1e-8,np.sign(a)[None,:],0)
 u=(2*d+p-Y)/2;g=(2*p+d-Y)/2;z=d+p-1;k=1-p
 ea=(1-a)*u;fb=(1-a)*g
 # A low e sign+, B low f sign+. phi of cost is -sg.
 # needed A sum sg*(z-e)+B sum sg*(-f) <= max(-sg_A-sg_B,0)
 mat=sg[:,None,:,None]*(z-ea)[None,None,:,None]/k-sg[None,:,None,:]*fb[None,None,None,:]/p-np.maximum(0,-sg[:,None,:,None]-sg[None,:,None,:])
 return mat.reshape((-1,2*n+1,2*n+1)),ea,fb
def opt(mat,ea,fb,d,p,y,rounds=10):
 l=len(ea);k=1-p
 em=np.zeros(l);em[0]=1
 def lp(C,T,obj,side):
  extra=np.empty((0,l));b=[]
  if side=='A':
   extra=np.array([-em]);b=[-(p+d-1)]
  res=linprog(obj,A_ub=np.vstack([C,extra]),b_ub=np.r_[np.zeros(len(C)),b],A_eq=np.ones((1,l)),b_eq=[T],options={'threads':1})
  return res.x
 for i in range(rounds):
  x=lp(mat@y,p,ea,'A')
  if x is None:return
  yn=lp(np.einsum('nij,i->nj',mat,x),k,fb,'B')
  if yn is None:return
  if np.linalg.norm(yn-y)<1e-8:break
  y=yn
 return x,y,p*(1+d-p)-.5-ea@x-fb@y
def show(arr):
 return ','.join(f'{2*i/(len(arr)-1):.2f}={v:.5f}'for i,v in enumerate(arr)if v>1e-6)
def check(n,d,p):
 mat,ea,fb=matrices(n,d,p);best=(-10,None)
 seen=set()
 for i in range(-1,2*n+1):
  y=np.zeros(2*n+1)
  if i==-1:y[n]=.25468746;y[-1]=1-p-y[n]
  else:
   if i==2*n:y[i]=1-p
   else:
    y[i]=min(1-p,.0083/fb[i]);y[-1]=1-p-y[i]
  t=opt(mat,ea,fb,d,p,y)
  if t is None:continue
  x,y,score=t
  if round(score,7) in seen:continue
  seen.add(round(score,7))
  if score>best[0]:best=score,(x,y)
  if score>-.001:print(i,round(score,9),show(x),' / ',show(y),flush=True)
 print('best',best[0],flush=True)
if __name__=='__main__':
 check(10,.53264706,.49822190)
