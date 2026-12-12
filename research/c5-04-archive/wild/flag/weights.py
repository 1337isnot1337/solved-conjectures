import numpy as np,ctypes as ct
from scipy.optimize import minimize
from time import process_time
import sys
arr=np.memmap("joint.bin",mode='r',dtype=[('ids','u4',(36,)),('w','f4')])
g,c=np.loadtxt("nodes",int).T
norm=c/np.bincount(g,c)[g]
n=len(g)
lib=ct.CDLL('./loss.so')
ptr=ct.c_void_p
lib.loss.argtypes=(ct.c_int,ptr,ptr,ptr,ptr);lib.loss.restype=ct.c_double
def raw(x):
 y=np.zeros(n);z=np.zeros(3)
 f=lib.loss(len(arr),arr.ctypes.data,x.ctypes.data,y.ctypes.data,z.ctypes.data)
 return f,y,z
p,q,z=raw(np.zeros(n))
prec=1/np.sqrt(np.bincount(g,q)[g]*norm/p)
print(len(arr),p,q.min(),prec.min(),prec.max(),process_time(),flush=True)
it=0
def fun(x):
 global it
 a=x*prec;a-=np.bincount(g,norm*a)[g]
 f,u,z=raw(a)
 y=u/f
 v=prec*(y-norm*np.bincount(g,y)[g])
 if it%3==0:
  print(it,round(np.log(f/p),8),'range',z.round(4),'grad',round(np.linalg.norm(v),8),round(np.max(abs(v)),8),'norm',round(np.linalg.norm(x),4),'cpu',round(process_time(),2),flush=True)
  np.save('sol.npy',x)
 it+=1
 return np.log(f/p),v
x=np.zeros(n) if len(sys.argv)<=2 else np.load(sys.argv[2])
r=minimize(fun,x,jac=True,method='L-BFGS-B',options={'maxiter':int(sys.argv[1]),'maxcor':20,'ftol':1.e-14,'gtol':1.e-7})
print(r.message,r.fun,process_time(),flush=True)
np.save('final.npy',r.x)

