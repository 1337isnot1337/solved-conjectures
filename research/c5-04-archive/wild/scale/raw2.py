from math import comb
from functools import cache
from itertools import product
from scipy.optimize import linprog
import numpy as np
n=45
def c(x,j):
 if x<j:return 0
 return comb(x,j)
@cache
def sig(u,v):
 ret=[]
 for x in range(u//2+1):
  for y in range(v//2+1):
   for z in range(max(0,u+v-x-y-23),min(u-2*x,v-2*y,22-x-y)+1):
    ret.append((1,x,y,z,10*c(x,3),c(z,3)+z*x*y,10*c(y,3)))
 return np.array(ret).T
def p(u,k):
 a=1
 for i in range(k):
  if u-3*i<3:return 0
  a/=comb(u-3*i-1,2)
 return a
@cache
def mean(u,v,h1=1.,h2=1.,h3=1.,mm=0):
 A=sig(u,v)
 wt=np.array([p(u,2)*h1,p(u,1)*p(v,1)*h2,p(v,2)*h3])
 target=wt@A[4:]
 b=[n,c(u,2),c(v,2),u*v]
 R=linprog((1-2*mm)*target,A_eq=A[:4],b_eq=b,options={'threads':1})
 if not R.success:raise ValueError(R.message)
 return float(R.x@target),tuple(float(x)for x in ((A[4:]@R.x)*wt))
def check():
 for j in range(3,8):
  u,v=3*j,n-3*j
  print(j)
  for i in [(),(0,),(0,1),(0,1,1)]:
   a,b=mean(u,v,*i)
   c,d=mean(u,v,*i,mm=1)
   print(i,round(a,4),[round(x,3)for x in b],round(c,4),[round(x,3)for x in d])
  for r in range(3):
   s=u-3*r;t=v-6+3*r
   a,b=mean(s,t,mm=1)
   print('after',r,round(a,4),[round(x,3)for x in b],round(mean(s,t,0.,1.,1.,1)[0],3))
if __name__=='__main__':check()

