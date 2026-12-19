import numpy as np
from scipy.linalg import toeplitz, solve,eigh
def pk(a,b,A,m=None):
 r=b/a
 if m is None:m=int(np.ceil(r))
 k=np.arange(1,m+1,2)
 lam=2-2*np.cos(np.pi*k/(m+1))
 res=4/(m+1)*np.sin(np.pi*k/(m+1))**2
 def coeff(x):
  u=np.sin(np.pi*x)**2
  return sum(v*u**i for i,v in enumerate(A))
 def pkb(x):
  p=coeff(x)
  K=sum(v/(l-p) for l,v in zip(lam,res))
  t=(x[:,None]+np.arange(b)[None,:])/b
  t=np.minimum(t,1-t)
  v=(np.sinc(a*t)/np.sinc(t))**2
  ratio=2*r*(np.sin(np.pi*a*t)**2)/(np.sin(np.pi*x[:,None])**2+1e-60)
  ratio[0,0]=2/r
  B=(v/(ratio+r*r*coeff(a*t))).sum(axis=1)
  return p,K,r/(8*B)
 return pkb
def primitive(n,N,q,p,K,c=0,y=0,mode=0):
 # c=s/b
 d=toeplitz(-p[:n]);d+=2*np.eye(n)
 for L,v in [(N,1-c),(N+1,c)]:
  j=np.arange(n-L)
  d[j,j+L]-=v;d[j+L,j]-=v
 m=N-y
 source=np.eye(n,m)
 if mode==1:source=np.column_stack([source,source[::-1]])
 if mode==2:source=(source-source[::-1])/np.sqrt(2)
 l=solve(d,source,assume_a='pos')
 M=source.T@l
 T=toeplitz(K[:m])
 if mode==1:T=np.kron(np.eye(2),T)
 val,vec=eigh(T-M,T)
 return round(val[0],5),np.round(vec[:4,0],3),np.round(vec[m-4:m,0],3)
def go(b,A,N=100):
 fn=pk(1,b,A)
 p,k,K=[np.fft.rfft(x).real/4096 for x in fn(np.arange(4096)/4096)]
 for s in range(b):
  n=b*N+s
  for c in sorted({s/b,0.,1.}):
   try:
    print(b,s,c,primitive(n-1,N,b,p,K,c,int(s==0),mode=1)[0],primitive(n-1,N,b,p,K,c,int(s==0),mode=2),flush=True)
   except Exception as e:print(e,flush=True)
if __name__=='__main__':
 go(5,[.21399,-.26765,-.10755])
 go(6,[.16626,-.19414,-.10177])
