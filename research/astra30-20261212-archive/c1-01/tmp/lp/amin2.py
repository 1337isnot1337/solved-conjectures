import numpy as np
from scipy.optimize import minimize_scalar
s=.024
def ff(l,d,show=False):
 e=s/l;L=.5-1.5*s*(l+2)-d
 T=(d+s*(2+l))/(d-e)
 v=max(1.,T/l,l*(.5-e/2)/(1-L)) # k upper from (1-L)>k*(1-r)
 x=min(v,max(v,0)) + 100*max(0,4*d-3*L*L)
 if show:print(l,d,L,T,v,x)
 return x
for l in np.arange(1,4.01,.05):
 a=s+2*s/l;hi=.092
 r=minimize_scalar(lambda d:ff(l,d),bounds=(a,hi),method='bounded')
 ff(l,r.x,True)
