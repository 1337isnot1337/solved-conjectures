import numpy as np,ctypes as ct
from scipy.optimize import minimize
from time import process_time
import sys
lib=ct.CDLL('./loss7.so')
ptr=ct.c_void_p
lib.loss.argtypes=(ptr,ptr,ptr);lib.loss.restype=ct.c_double
lib.prep.argtypes=(ptr,ptr,ct.c_int);lib.prep.restype=ct.c_int
g,c=np.zeros((2,320000),dtype=np.int32)
mode=int(sys.argv[1]);n=lib.prep(g.ctypes.data,c.ctypes.data,mode)
g=g[:n];c=c[:n];norm=c/np.bincount(g,c)[g]
def raw(x):
 y=np.zeros(n);z=np.zeros(2)
 f=lib.loss(x.ctypes.data,y.ctypes.data,z.ctypes.data)
 return f,y,z
p,q,z=raw(np.zeros(n))
prec=1/np.sqrt(np.maximum(1.e-13,np.bincount(g,q)[g]*norm/p))
print(n,p,q.min(),np.sum(q==0),prec.min(),prec.max(),process_time(),flush=True)
it=0
def fun(x):
 global it
 a=x*prec;a-=np.bincount(g,norm*a)[g]
 f,u,z=raw(a)
 y=u/f
 v=prec*(y-norm*np.bincount(g,y)[g])
 if it%3==0:
  print(it,round(np.log(f/p),8),'range',z.round(3),'grad',round(np.linalg.norm(v),8),round(np.max(abs(v)),8),'norm',round(np.linalg.norm(x),4),'cpu',round(process_time(),2),flush=True)
  np.save('sol'+str(mode)+'.npy',x)
 if z[1]<-0.1:raise SystemExit
 it+=1
 return np.log(f/p),v
x=np.zeros(n)
r=minimize(fun,x,jac=True,method='L-BFGS-B',options={'maxiter':int(sys.argv[2]),'maxcor':15,'ftol':1.e-13,'gtol':1.e-6})
print(r.message,r.fun,process_time(),flush=True)
