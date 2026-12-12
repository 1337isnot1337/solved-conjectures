import numpy as np
from mgram import T,basic
def constants(q=.7):
 # tangent lower bound arcsin, all points for q>=.69
 a=np.sqrt(1-q*q)
 return a,1-(q/a-np.arcsin(q))*2/np.pi
def take(p,mm=.08,q=.70,fac=1.25,tt=(0.,.08,.18,.34,.55)):
 a=(1-q*q)**.5
 # m<= p/2-p/pi * (r/a+asin q-q/a). r mean <=π a (1/2−m/p) +q-a asin q
 cap=np.pi*a*(.5-mm/p)+q-a*np.arcsin(q)
 hfac=fac/(fac-1)
 for t in tt:
  E,Z,A,B=basic(p,t)
  S=(A+B)/2;H=(A-B)/2
  def f(x,y):return np.einsum('ijk,i,j->k',T,x,y)
  yield t,(cap+fac)*f(E,E),f(Z+fac*S,E),f(S,Z+fac*S)+hfac*f(H,H)
def show(x,p=.29):
 for a,A,B,C in take(p):
  print(a,'w',C@x/(B@x),'slack',(A@x-(B@x)**2/(C@x))/p)
def add(x,p=.29):
 t=[]
 for a,A,B,C in take(p,tt=(0,.06,.1,.15,.19,.28,.35,.5,.70,1.)):
  w=B@x/(C@x)
  r=A-2*w*B+w*w*C
  if r@x< -1.e-11:t.append(r)
 return t
def mats(p):
 for a,A,B,C in take(p):
  yield 2,np.arange(2),np.stack([A,B,B,C])
if __name__=='__main__':
 import sys
 for f in sys.argv[1:]:show(np.load(f)[-410:])
