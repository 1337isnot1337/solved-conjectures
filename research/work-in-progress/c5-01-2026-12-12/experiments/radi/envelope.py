import numpy as np
from scipy.optimize import minimize_scalar
from scipy.integrate import quad
from scipy.special import erfc
from math import *
a=.231
b=sqrt(2)/3
def boundary(s):
 if s<.00001:return sqrt(1+s)
 if a*s<=pi/2:return sqrt(1+s)*cos(a*s)
 # loss
 peak=b*b*s
 z=minimize_scalar(lambda h: cos(h)*exp(-h*h/2/peak),bounds=(pi/2,min(a*s,pi)),method='bounded')
 return z.fun*exp(s/2)
def w(t):return sqrt(2/pi)*exp(-t*t/2)
for x in np.arange(0,16,.5):
 print(x,round(boundary(x),4),round(1+.37*x-.08*x*x,3))
for r in [.6,.7,.75,.78,.8,.81,.82,.83,.84,.85,.87,.90,.94,.95]:
 for shift in (0,1-r):
  f=quad(lambda t: boundary(t*t*r+shift)*w(t),0,35,epsabs=1e-6)[0]
  print(round(r,2),round(shift,2),round(f,6))
