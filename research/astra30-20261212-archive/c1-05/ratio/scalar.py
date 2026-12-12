import numpy as np
from scipy.spatial import ConvexHull
c=np.sqrt(2)-1
g=lambda a:a-np.mod(a,1)*(1-np.mod(a,1))
def cloud(s):
 a=np.r_[np.linspace(0,2,201),np.linspace(2,7,26),c]
 A,B=np.meshgrid(a,a);M=np.r_[np.arange(0,1.001,.01),1]
 rr=[]
 for m in M:
  for n in [0,1-m]:
   if m==0 or n==0:
    a1=a
    m1=m+n
    r=g(a1)*(s+(1-s)*m1)
    t=g(2*a1)*(s+(1-s)*m1)/4
    h=2*c*a1*m1-(s+(c*c-s)*m1)
    q=h+1-s-(1-s)*m1-r
    rr.append(np.stack([q,h-t,h,t,a1,np.full(a1.shape,m1)],axis=-1))
 # treat only one group; others additive if m+n=1
 return np.concatenate(rr)
for s in [.5,.44,.438,.425,.42,.415,.41,.4,.35,.3,.25,.2,.15,.1]:
 M=cloud(s)
 cur=0
 for i in M[M[:,0]>1.e-8][::10]:
  Y=(i[2]+M[:,2]-2*np.maximum(i[3],M[:,3]))
  V=np.minimum(i[0]+M[:,0],Y)
  k=V.argmax()
  if V[k]>cur:
   cur=V[k];b=i,M[k]
 print(s,cur,b if cur>0 else '',flush=True)
