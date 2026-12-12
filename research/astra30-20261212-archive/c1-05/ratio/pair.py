import numpy as np
L=2**.5
def lower(s,t,a,b):
 d=(s+t)/2; r=2*L/(a+b)
 return np.where(r>=1+np.minimum(s,t),d,np.where(r>=1,2+d-r,1+d*r/(2*r-1)))
t=np.arange(.01,1.001,.01)[:,None]
for f in [0,.15,.25,.4,.5,.7,1,-.3]:
 print(f)
 for s in [.1,.2,.3,.4,.4143,.45,.55,.7,.8,.9,1]:
  a=np.linspace(1,2*L/(1+s),101)
  b=np.maximum(1,a*(t/s)**f)
  Q=np.where(b>2*L/(1+t)+1e-9,999,(lower(s,t,a,b)-L*a*t)/t)
  i,j=np.unravel_index(Q.argmin(),Q.shape)
  if Q.min()<-1e-8:print('%.2f: %.3f (%.2f/%.2f/%.2f)'%(s,Q.min(),t[i,0],a[j],b[i,j]),end=' ')
 print()
