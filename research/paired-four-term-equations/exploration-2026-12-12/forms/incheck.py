import numpy as np
from scipy.linalg import toeplitz
D=10**5
ps={5:(21399,-26765,-10755),6:(16945,-24942),7:(13479,-19831),8:(10933,-16103),9:(9000,-13000),10:(7600,-11000),11:(6400,-9800),12:(3100,-1000),13:(2740,-900),14:(2400,-800),15:(2150,-800)}
def setup(b,s,N):
 h=len(ps[b])-1
 n=b*N+s
 x,y,z=(*ps[b],0)[:3]
 p=np.zeros(n,dtype=np.int64)
 p[:3]=[8*x+4*y+3*z,-2*y-2*z,z//2]
 # actual z/2 for sin^4; use twice scaled
 p[:3]=[16*x+8*y+6*z,-4*y-4*z,z]; d=16*D
 G=np.arange(n-1)
 U=n-1+np.arange(n-b)
 V=U+n-b
 A=np.zeros((V[-1]+1,V[-1]+1),np.int64)
 g=b*(2*d*np.eye(n-1,dtype=np.int64)-toeplitz(p[:n-1]))
 for L,c in [(N,b-s),(N+1,s)]:
  j=np.arange(n-1-L);g[j,j+L]-=c*d;g[j+L,j]-=c*d
 A[:n-1,:n-1]=2*g
 pfull=np.r_[p[:0:-1],p]
 ker=np.convolve(np.convolve(pfull,np.ones(b,dtype=np.int64)),np.ones(b,dtype=np.int64))
 v=b*ker[n+b-2:n+b-2+n-b]
 v[0]+=2*d
 for x,side in [(U,1),(V,-1)]:
  A[x[0]:x[-1]+1,x[0]:x[-1]+1]=toeplitz(v)
  j=(np.arange(len(U))//b)+1
  y=G[j-1 if side==1 else n-j-1]
  A[x,y]+=4*d;A[y,x]+=4*d
 col=np.r_[G%N,np.arange(len(U))//b,(s-2-np.arange(len(U))//b)%N]
 return A/(2*d),col
def test(A,col,h,l,steps=30):
 N=max(col)+1
 def sel(t):return np.concatenate([np.flatnonzero(col==d) for d in range(t,t+h)])
 x,y=sel(l),sel(l+h)
 U=A[np.ix_(x,x)]
 assert np.allclose(U,A[np.ix_(y,y)])
 B=A[np.ix_(x,y)]
 n=len(x)
 assert n==h*b*3
 assert np.allclose(A,A.T)
 lo=hi=U.copy()-np.eye(n)*.0001
 for i in range(steps):
  lo=U-np.eye(n)*.0001-B.T@np.linalg.solve(lo,B)
  hi=U-np.eye(n)*.0001-B@np.linalg.solve(hi,B.T)
 P=(hi+U-lo)/2 # P? P>= B(A-P)^-1 B.T=U-hi ; P<= U-B.T P^-1 B=lo
 P=(lo+U-hi)/2
 def mineig(A):return np.linalg.eigvalsh(A)[0]
 def test(P):
  edge=np.block([[P,B],[B.T,U-P]])
  a=A.copy()
  a[np.ix_(x,x)]-=P;a[np.ix_(y,y)]-=U-P
  a[np.ix_(x,y)]=0;a[np.ix_(y,x)]=0
  return mineig(edge),mineig(a)
 return [*test(P),*test(U*.5),mineig(lo+hi-U)]
if __name__=='__main__':
 for b in ps:
  h=len(ps[b])-1
  for s in range(b):
   l=s
   N=l+h*2+2
   A,c=setup(b,s,N)
   res=test(A,c,h,l)
   print(b,s,'size',len(c),np.round(res,6),flush=True)
