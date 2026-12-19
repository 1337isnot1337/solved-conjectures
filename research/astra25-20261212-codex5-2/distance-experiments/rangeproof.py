from trees import *
def psd(s,x):
 C,o,v=mat(s);o=o.astype(int);n=len(s)+2
 g,h,L,d=H(C,x); z=v@np.exp(1j*np.r_[0,x]);z-=z.mean()
 B=np.zeros((n,n))
 a=o[:,-1]>1; c=C[~a]
 b=np.ones(len(o));b[~a]-=np.abs(c)@L
 B[o[:,0],o[:,1]]=-b/(d**2)
 M=B+B.T;M-=np.diag(M.sum(axis=0)); r=abs(z)**2
 T=r@M@r
 Q=(v[:,:]@np.exp(1j*np.r_[0,x]))
 edges=np.abs(c).T@(z[o[~a,0]]+z[o[~a,1]])
 value=np.real((edges[1:]-edges[0]).conj()@h@(edges[1:]-edges[0]))
 return np.array([sum(((r[o[:,0]]-r[o[:,1]])/d)**2),n*(n-1)*(2*r.mean()-.5)]),T,value,L
def runp(n):
 k=n-2
 for s in words(n):
  C,o,v=mat(s);r=root(C,np.arange(1,k+1)*pi/n)
  if not r:continue
  x,h,l,d=r
  if max(d)>1.000001:continue
  e,t,v,y=psd(s,x)
  print(''.join('+' if w==1 else '-' for w in s),min(l)>-1e-6, np.round(e,4),round(float(t),7),round(float(v),7),flush=True)
if __name__=='__main__':
 for n in range(4,11):runp(n)
