import numpy as np
def geom(r,t):
 y=r*np.exp(1j*t);b=1+y;c=4/(3-y);d=c-b
 if abs(b)>abs(c):b,c=c,b;d=-d
 L=abs(b)+abs(d);p=abs(b)/L
 return p,(np.angle(d/b)),np.log(L*(3-r)/4),np.log(abs(c)*(3-r)/4)
for r in (.5,.6,.65,.7,.75,.85,.95,.99):
 for f in (.25,.5,1,1.6):
  p,g,h,k=geom(r,(1-r)*f)
  print(r,f,round(1-p,4),round(g,3), round(h,6),round(h/(4*p*(1-p)*np.sin(g/2)**2),4))
