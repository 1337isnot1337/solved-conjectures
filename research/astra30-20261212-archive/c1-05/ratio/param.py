import numpy as np
L=2**.5
s=np.arange(.0001,1.00005,.0001)
def v(s):
 H=np.minimum((1+s)/2,(s+np.sqrt(s**2+1.5*(1-s)*s))/1.5)
 return H*(1+H-s)/(1.5*H-s)
V=v(s)
def ratio(w,r,f):
 return ((V-2*s)*(w-1)/(s*r-1)+s)/(2*(w-(1+s*r)/2))
for r in [1.00001,1.002,1.006,1.01,1.02,1.04,1.05,1.07,1.1,1.2,1.25,1.3,1.5,2,2.5,3,4,6,7,10,12,20,40]:
 a=ratio(L,r,0)
 b=ratio(4/(1+s),r,0)
 i=np.argmax(np.where(s*r<1-1e-7,a,-999));j=np.argmin(np.where((s*r>1+1e-7)&(4/(1+s)>(1+s*r)/2),b,999))
 print('%.4f: %.5f (%.3f)  %.5f (%.3f)'%(r,a[i],s[i],b[j],s[j]))
