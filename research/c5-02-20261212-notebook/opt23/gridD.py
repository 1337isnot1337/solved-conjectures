from gridfast import *
from scipy.optimize import OptimizeWarning
warnings.filterwarnings("ignore",category=OptimizeWarning)
@lru_cache(4)
def disps(n):
 # entries i,j,k,l = a,b;a',b'. choose i largest, j>=k
 i,j,k,l=np.indices((n,n,n,n),dtype=np.int16).reshape(4,-1)
 ok=(i>=j)&(j>=k)&(i>=l)&(i+j<n)&(j+l<n)
 ok&=(i+k<n)&(k+l<n)
 h=np.vstack([x[ok] for x in (i,j,k,l)]).astype(float)/n
 i,j,k,l=h
 return np.asarray([i+j,i-j,k+l,k-l]),np.asarray([i+k,i-k,j+l,j-l])
def bound(z):
 s,d,t,u=z
 a,b,h=normalize(*z)
 return a*.5*(1/(1-(s+d)*.5)+1/(1-(s-d)*.5))+b*.5*(1/(1-(t+u)*.5)+1/(1-(t-u)*.5))
def matD(n):
 Z,W=disps(n)
 a=normalize(*Z)[2];b=normalize(*W)[2]
 r=b/(a+b)
 z=np.arange(n)/n
 R=np.array([1.+0*z,z,0*z,0*z])
 def row(f):return np.concatenate((r*f(Z)+(1.-r)*f(W),f(R)),axis=-1)
 return np.vstack([row(lambda z:lift(*z)),row(bound)]),lambda cut:row(lambda z:score(*z,cut))
def solveD(p,x,cut=.12,n=22):
 A,ev=matD(n)
 from scipy.linalg import qr
 F=np.vstack([assemble(p),out[False,()]*(1-p)/(1-2*p)])
 y=linprog(-(F@x),A_ub=A.T,b_ub=ev(cut),bounds=[(-1e4,1e4)]*(len(F)-1)+[(-1e4,0)],method='highs-ds',options={'threads':1})
 if not y.success:raise ValueError(y.message)
 return y.x@F-cap(p),y.x
if __name__=='__main__':
 import sys,time
 t=time.process_time()
 x=np.load('wide29.npy')[-410:];F=assemble(p)
 print(F.shape,cap(p)@x)
 for n in [10,14,18,20,25,30]:
  r,y=solveD(p,x,.12,n)
  print(n,disps(n)[0].shape,round(r@x,8),round((r@x+cap(p)@x),8),np.max(abs(y)),y[-1],time.process_time()-t,flush=True)
 print(y)

