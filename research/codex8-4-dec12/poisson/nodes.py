import numpy as np,math
from fractions import Fraction as F
for k,a in [(24,25),(32,29),(64,57),(100,83),(128,107),(256,187),(512,340),(1024,638),(2048,1200)]:
 t=k/2/a; x=np.linspace((1-np.sqrt(t))**2,(1+np.sqrt(t))**2,120001); y=2/np.pi*np.arccos(np.minimum((1+x-t)/(2*np.sqrt(x)),1))
 mu=np.r_[0,np.cumsum((y[:-1]+y[1:])/2)*(x[1]-x[0])*a]
 nodes=np.floor(a*np.interp(np.arange(1,k+1)-.5,mu,x)).astype(int)
 c=nodes[:,None]-nodes[None,:];np.fill_diagonal(c,1)
 err=(np.log(nodes).sum()-np.log(nodes)-np.log(np.abs(c)).sum(axis=1))+np.array([math.lgamma(n+1)-n*math.log(a) for n in nodes])
 print(k,a,'ratio',np.exp(max(err))*10*k, 'range',nodes[0],nodes[-1], flush=True)
 if k<=128 and np.exp(max(err))*10*k<1:print(nodes.tolist())
