import numpy as np
for b in [.005,.06,.15,.31,.4,.49]:
 j=np.sin(np.pi*b);c=np.cos(np.pi*b)
 for x in [0,5,25]:
  y=np.arange(-10000,10000)*.05+.025
  d=(x-y)/2
  K=j/(2*np.pi)/np.tanh(b*d)/(np.sinh(b*d)**2+j*j)*(np.tanh(x/2)-np.tanh(y/2))*(np.cosh(b*x)-c)
  print(b,x,np.sum(K)*.05)
