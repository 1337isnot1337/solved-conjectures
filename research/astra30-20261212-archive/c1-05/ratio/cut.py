import numpy as np
L=2**.5
s=np.arange(.0001,1.00005,.0001)
def v(s):
 H=np.minimum((1+s)/2,(s+np.sqrt(s**2+1.5*(1-s)*s))/1.5)
 return H*(1+H-s)/(1.5*H-s)
V=v(s)
def ratio(w,r,f):
 return ((V-2*s)*(w-1)/(s*r-1)+s)/(2*(w-(1+s*r)/2))
print(s[V<1+s-1e-9].max(), V.min())
K=.5
for r in [1,1.005,1.01,1.013,1.015,1.02,1.05,1.1,1.15,1.2,1.25,1.333,1.4,1.5]:
 a=ratio(L,r,0)
 t=s[(s*r<1)&(a>K+1e-6)]
 b=ratio(4/(1+s),r,0)
 good=s[(s*r>1)&(b<K-1e-6)]
 if len(t)>0: print(r,t[0],t[-1])
 if len(good)>0:print('bad',r,good[0],good[-1])
