import numpy as np
def bound(w,L,a):
 t=np.arange(.0001,1.00001,.0001)
 c=(t/w)**a
 H=np.maximum((w+t)*.5,1+.5*(w+t)+(w+c*t-2*L)/(1+c))
 return (min(H/t), t[np.argmin(H/t)])
for a in [0.25,.5,1,1.25]:
 print("a=",a)
 for w in [1,.95,.9,.85,.8,.75,.65,.55,.5,.4,.25]:
  print(w,' '.join(['%.3f/%.2f'%(b*L,t) for L in [(1+w)/2,1,1.1,1.2,1.3,2**.5] for b,t in [bound(w,L,a)]]))
