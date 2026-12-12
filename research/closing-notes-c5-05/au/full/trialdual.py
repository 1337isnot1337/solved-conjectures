from trial import *
def gap(s,G,J,w,Z):
 D=G@J/J
 R=(J*D**.5).swapaxes(1,2)
 M=D.swapaxes(1,2)**-.5
 W=power(M[:,:,:,None]*Z[:,None,:,:]*M[:,:,None,:],s)
 L=(R[:,:,:,None]*W*R[:,:,None,:]).sum(axis=(1,2,3))
 return L/(np.maximum(0,np.linalg.eigvalsh(Z))**s).sum(axis=1)
if __name__=='__main__':
 for s in [1.3,2.,2.5,3.,3.4,4.,5.,8.,16]:
  G,J,w=gen(s,14000)
  rng=np.random.default_rng(342124)
  H=rng.uniform(0,1,(len(G),2,2));H[:len(G)//2,1,:]*=.1
  Z=H@H.swapaxes(1,2)
  R=gap(s,G,J,w,Z)
  print(s,R.max(),(R>1.0000001).sum(),flush=True)
  if R.max()>1.000001:
   i=R.argmax();print('G=',G[i].round(4).ravel(),'J=',J[i].round(4).ravel(),'Z=',Z[i].round(4).ravel(),flush=True)
