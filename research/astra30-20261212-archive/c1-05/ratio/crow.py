exec(open("rneed.py").read().split('for i in range(q):')[0])
def table(s,t,h,u,v):
 def pair(s,u):
  p=np.minimum(1.14*s,.10+.90*s)
  hi=np.minimum(h,1+s);hj=(1+s)*u+(1-u)*(1+2*s-hi)
  b=np.sqrt(2)*p*np.sqrt(hj/hi)
  return b,np.sqrt(np.maximum(hj-b,0))
 b,a=pair(s,u);d,e=pair(t,v)
 return np.sqrt(b*d),np.maximum((s+t)/2,1+s+t-h),a*e
arr=np.unique(np.r_[np.linspace(.001,1,50),5/12,.39645,.01,.995,.999])
s,t=np.meshgrid(arr,arr)
Hs=[np.maximum(s,t),1+s,1+t,1+(s+t)/2,1+np.maximum(s,t)]
S,T=np.broadcast_arrays(s[...,None,None],t[...,None,None])
s,t,h,u,v=np.broadcast_arrays(S+np.zeros((1,1,5,4)),T,np.stack(Hs,axis=2)[...,None],np.array([0,1,0,1]),np.array([0,0,1,1]))
P,N,Z=table(s,t,h,u,v)
D=np.zeros((q+1,q+1,q+1))
def get(C,info=False):
 res=(P-C*N)/np.maximum(Z,1e-14)
 k=np.unravel_index(np.argmax(res),res.shape)
 if info:return np.round([C,res[k],s[k],t[k],h[k],u[k],v[k]],4)
 return res[k]
for a in range(1,q+1):
 for b in range(a,q+1):
  for d in range(1,min(a,b)+1):
   if a+b-d>q or a==b==d:continue
   C=(1-gain(a,b,d))/sqrt(H[a-1]*H[b-1])
   D[a,b,d]=D[b,a,d]=get(C)
   if C<1.7: print(a,b,d,get(C,True))
np.save('dmat'+sys.argv[1],D)
