from sim import *
def hcalc(N=20,L=28):
 t=np.sort(np.geomspace(1e-5,1.,L+1)[1:])[::-1]
 ss=t[1:]/t[:-1]
 m=np.array([kstep(s,1.,N) for s in ss]).real
 b=np.ones(N+1); d=np.zeros((N+1,L)); e=np.zeros((N+1,L,L)); a=np.arange(N+1)
 d[:,-1]=a;e[:,-1,-1]=a*a
 for i in range(L-2,-1,-1):
  M=m[i]
  M1=(a[:,None]-a)*M
  M2=(a[:,None]-a)*M1
  e=(M@e.reshape(N+1,-1)).reshape(e.shape)
  B=M1@d
  e[:,i]+=B;e[:,:,i]+=B;e[:,i,i]+=M2@b
  d=M@d;d[:,i]+=M1@b
  b=M@b
 assert abs(b-1).max()<1e-8
 v=np.cumsum(d,axis=0)*2
 h=2*np.cumsum(e,axis=0)
 for j in range(N+1): h[j]+=2*d[:j+1].T@d[j::-1]
 return t,v,h
if __name__=="__main__":
 from scipy.linalg import eigh,null_space
 t,v,h=hcalc(120,40)
 w=t-np.r_[t[1:],0]
 z=null_space(w[None,:])
 for n in [3,4,5,7,9,12,16,20,24,32,40,50,60,80,100,120]:
  ref=n*(n*n-1)/3
  cov=h[n-1]
  cmax=eigh(z.T@cov@z,z.T@np.diag(w)@z,eigvals_only=True)[-1]/ref
  cmax2=eigh(cov,np.diag(w),eigvals_only=True)[-1]/ref
  p2=2*ref*np.diag(w)+4*np.einsum('i,ijk->jk',np.arange(n-1,0,-1),h[:n-1])+4*v[:n-1].T@v[n-2::-1]
  # p2 has extra phase shift terms when w nonzero
  p2a=np.einsum("i,ij->j",np.arange(n-1,0,-1),v[:n-1])
  p2+=4*(w[:,None]*p2a+w*p2a[:,None])-ref*np.diag(w)
  p2c=eigh(cov,p2,eigvals_only=True)[-1]
  p2p=eigh(cov,h[n-2]+2*(n-1)*np.diag(w)+v[n-2,:,None]*w+v[n-2]*w[:,None],eigvals_only=True)[-1]
  print(n,*[round(x,6)for x in [cmax,cmax2,p2c,p2p]])
