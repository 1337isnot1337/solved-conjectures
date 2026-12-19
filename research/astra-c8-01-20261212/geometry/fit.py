import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from math import *
import numpy as np
from scipy.optimize import linprog
w=2.6
for R,P,h in [(.484,.589,.596),(.484,.588,.597),(.4841,.586,.598),(.4845,.587,.598),(.4845,.584,.602),(.485,.58,.606)]:
 F=lambda x:sqrt(2*R**2+P*P-2*R*P*cos(x))
 g=h+w/2;f=lambda x:w*R*P*sin(x)/F(x)
 nat=R*w*cos(w/4);L=2*R*sin(w/4)
 print(R,P,h,*[round(x,7) for x in (nat,L,F(h),F(g),f(h),f(g),.5/min(f(h),f(g)))])
z=np.linspace(1.e-5,.65,501);s=np.sin(z);c=z*np.cos(z);rhs=z**2/s
r=linprog([0,0,1],np.block([[s[:,None],c[:,None],-np.ones((501,1))],[-s[:,None],-c[:,None],-np.ones((501,1))]]),np.r_[rhs,-rhs],bounds=(None,None),method='highs',options={'threads':1})
print(r.x)
for a,b in [(round(r.x[0],4),round(r.x[1],4)),(2.09,-1.093)]:
 y=(a*s+b*c)-rhs
 print(a,b,np.min(y),np.max(y),np.min(y/s),np.max(y/s))
