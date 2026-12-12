from median import prob
import scipy.sparse as sp
from scipy.optimize import linprog
import scipy.optimize as opt
import numpy as np
from functools import cache
import warnings
warnings.filterwarnings("ignore",category=opt.OptimizeWarning)
@cache
def q(a,b,c):
 if b>1:
  q0,q1,q2=q(a,b-1,c+2),q(a,b-1,c),0
  return q0/3+q1*2/3
 if a>0:return q(a-1,b,c+1)*2/3 + q(a-1,b,c-1)/3
 if b>0:return q(0,0,c+2)/3+q(0,0,c)*2/3
 return float(c<0)
def estimate(m=14,u=0,strict=False,kmax=35):
 rows=[];cols=[];vs=[]
 ub=np.zeros(m*7)
 p=[];order=[]
 def add(j,x):
  if x:
   rows.append(j);cols.append(len(p));vs.append(x)
 for i in range(m):
  ub[i]=3;ub[i+m]=-3;ub[i+2*m]=3;ub[i+3*m]=-3;ub[i+4*m]=0
  ub[i+5*m]=-3*(3*i+2)*(i+1)/2
  for c in range(3):
   for x in range(3*i+1):
    for y in range(max(0,u-x-c,(3*i)//2-x-c),kmax+1):
     d=c+x+y
     if d>m*3+4:continue
     if strict and (x*2<3*i): continue
     a,b,h=(x,0,0) if x<=i else (2*i-x,x-i,0) if x<=2*i else (0,3*i-x,x-2*i)
     w=q(a+y,b,c+h)
     ub[i+6*m]=1;add(i+6*m,int(c==0));add(i,1);add(i+m,-1);add(i+2*m,c);add(i+3*m,-c)
     for j in range(i,m):
      add(j+4*m,3*i-x-(y if j>i else 0))
      add(j+5*m,-d)
     p.append(w);order.append((i,c,x,y,d,round(w,4)))
 A=sp.csr_matrix((vs,(rows,cols)),shape=(len(ub),len(p)))
 r=linprog(-np.array(p),A,ub,options={'threads':1})
 print(m,u,strict, -r.fun,flush=True)
 if u==0:
  for v,t in zip(r.x,order):
   if v>.01:print(round(v,2),*t)
for u in [0,8,14,18]:
 estimate(15,u,True)
