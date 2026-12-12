import numpy as np
np.seterr(divide='ignore',invalid='ignore')
def test(n,s,seed):
 ran=np.random.default_rng(seed)
 def logu(a,b):return np.exp(ran.uniform(np.log(a),np.log(b),n))
 def sym(x,z,y):
  return np.moveaxis(np.array([[x,z],[z,y]]),-1,0)
 def rot(u):
  o=1/np.hypot(u,1)
  return np.moveaxis(np.array([[o,-u*o],[u*o,o]]),-1,0)
 def mul(X,M):
  return X@M@np.swapaxes(X,1,2)
 def diag(x,y):return sym(x,0*x,y)
 def pow(M,t):
  d,U=np.linalg.eigh(M)
  return mul(U,diag(d[:,0]**t,d[:,1]**t))
 r=logu(.001,.999)
 t=r**((s-1)/2+ran.uniform(0,1,n))
 v=logu(1,10)/np.sqrt(t);u=t*v;o=np.ones(n)
 G=mul(rot(u),diag(o,r))
 J=rot(u)@diag(o,r**((s-1)/2))@rot(-v)
 C=G@J;a=J[:,0,0];b=-J[:,1,0];c=J[:,0,1];d=J[:,1,1]
 X=C[:,0,0]/a;Y=C[:,1,0]/b;U=C[:,0,1]/c;V=C[:,1,1]/d
 k=b/a;l=c/d
 AL=a*a/X**(s-1);BE=b*b/Y**(s-1);XI=c*c/U**(s-1);ET=d*d/V**(s-1)
 A=logu(.01,10);B=logu(.01,10);K=np.sqrt(A*B)*ran.uniform(.01,1,n);D=Y*logu(.01,10)
 Z=sym(A,K,B);P=A-K**2/(B+D)
 M=A+K/l;N=B+l*K
 S=(np.linalg.eigvalsh(Z)**s).sum(axis=1)
 G1=(S+BE*D**s-AL*P**s-XI*M**s-ET*N**s)/S
 m=a*a*X-b*b*Y
 F1=(a*a*A-2*a*b*K+b*b*B)**s/m**(s-1)
 W=mul(diag(U**-.5,V**-.5),Z);w=(np.array([c*np.sqrt(U),d*np.sqrt(V)]).T)[:,:,None]
 F2=np.squeeze(np.swapaxes(w,1,2)@pow(W,s)@w,axis=(1,2))
 G2=(S-F1-F2)/S
 G3=(S-F1-XI*M**s-ET*N**s)/S
 Q=mul(diag(U**.5,V**.5),pow(W,s));F3=Q[:,0,0]*c*c+Q[:,1,1]*d*d+2*Q[:,0,1]*c*d
 assert np.max(abs(F3-F2)/S)<1e-8
 G4=(S+BE*D**s-AL*P**s-F2)/S
 et=mul(rot(v),diag(o,r))
 T=logu(.0001,3000)
 et12=et[:,0,1]
 W0=k*(B+D)
 rat=a/(d*T*et12)
 x=T*X/(P+T*X);y=T*U/(M+T*U);z=T*V/(N+T*V)
 part= (K-W0)**2/W0-(K*x-W0*z)**2/(W0*(1+rat*W0))
 ra1=part+(c*d/(a*b))*K*(x-z)**2/(1+(d/a)**2*rat*K)
 ra2=part+c*d/(a*b)*K*(y-z)**2+c/b*T*et12*(x-y)**2
 eigs,E=np.linalg.eigh(Z)
 L=E.transpose(0,2,1)@J@rot(v)
 res=(L**2*eigs[:,:,None]**2/(eigs[:,:,None]+T[:,None,None]*np.stack((o,r),axis=1)[:,None,:])).sum(axis=(1,2))
 ra3=res-a*a*P**2/(P+T*X)+b*b*D**2/(D+T*Y)-c*c*M**2/(M+T*U)-d*d*N**2/(N+T*V)
 def h(u,v):
  return u-v*np.log1p(u/v)
 res2=(L**2*h(eigs[:,:,None],T[:,None,None]*np.stack((o,r),axis=1)[:,None,:])).sum(axis=(1,2))
 ra4=res2-a*a*h(P,T*X)+b*b*h(D,T*Y)-c*c*h(M,T*U)-d*d*h(N,T*V)
 print(s,' '.join('%d/%.3g'%((g<-1e-8).sum(),g.min())for g in [ra3,ra4]))
 for g in [ra4]:
  if g.min()<-1.e-8:
   i=np.argmin(g)
   print(' ',' '.join('%.4g'%z[i]for z in [r,t,u,v,A,K,B,D,T,k,l,x,y,z,W0]),'G', G[i].flatten().round(5))
if __name__=='__main__':
 for i,s in enumerate([1,1.01,1.1,1.3,1.5]):
  test(32000,s,i)
