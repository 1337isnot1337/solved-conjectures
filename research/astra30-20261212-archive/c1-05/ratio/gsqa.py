from gsq import *
def til(X,k=.3,l=.0,m=0):
 h=X[:,1:5];p=X[:,5:].reshape(-1,2,2)
 a=np.c_[p.sum(axis=2),p.sum(axis=1)]
 v=1+k*(a[:,[1,0,3,2]]-a)+l*(h[:,[1,0,3,2]]-h)+m*(h[:,[2,3,0,1]]+h[:,[3,2,1,0]]-h-h[:,[1,0,3,2]])
 return v
def requ(X,v,la=.06):
 h=X[:,1:5]
 p=X[:,5:].reshape(-1,2,2)
 a=np.c_[(p*v[:,None,2:]).sum(axis=2),(p*v[:,:2,None]).sum(axis=1)]-h*v
 r=1/7+la*(4/7-a)
 k=.5*(np.sqrt(r[:,:2,None])+np.sqrt(r[:,None,2:]))**2
 G=(p-k)/np.maximum(p,2*p-.5858)
 H=np.maximum(0,G)
 T=(H**2).sum(axis=(1,2))
 d=H[:,0,0]*H[:,1,1]-H[:,0,1]*H[:,1,0]
 norm=(.5*(T+np.sqrt(np.maximum(0,T*T-4*d*d))))**.5
 return G,norm,a
if __name__=='__main__':
 for l in [.05,.06,.065,.07,.08,.10,.12]:
  for k in [0,.05,.10,.15,.20,.25,.35,.5]:
   z=til(V,k,0,.04)
   G,n,a=requ(V,z,l)
   use=V[:,5:].sum(axis=1)<3.95
   i=np.argmax(n*use)
   print(l,k,round(n[i],5),np.round(V[i,1:],2))
