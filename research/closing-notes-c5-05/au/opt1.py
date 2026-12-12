import numpy as np
np.seterr(divide='ignore',invalid='ignore')
def test(n,s,seed,params):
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
 r=params[:,0];t=r**((s-1)/2+params[:,1]);v=params[:,2]/np.sqrt(t);u=t*v
 G=mul(rot(u),diag(o,r))
 J=rot(u)@diag(o,r**((s-1)/2))@rot(-v)
 C=G@J;a=J[:,0,0];b=-J[:,1,0];c=J[:,0,1];d=J[:,1,1]
 X=C[:,0,0]/a;Y=C[:,1,0]/b;U=C[:,0,1]/c;V=C[:,1,1]/d
 k=b/a;l=c/d
 AL=a*a/X**(s-1);BE=b*b/Y**(s-1);XI=c*c/U**(s-1);ET=d*d/V**(s-1)
 A=logu(.01,10);B=logu(.01,10);K=np.sqrt(A*B)*ran.uniform(.01,1,n);D=Y*logu(.01,10)
 A=o;B=params[:,3]; K=params[:,4]*np.sqrt(B);D=params[:,5]*B
 Z=sym(A,K,B);P=A-K**2/(B+D)
 M=A+K/l;N=B+l*K
 S=(np.linalg.eigvalsh(Z)**s[:,None]).sum(axis=1)
 G1=(S+BE*D**s-AL*P**s-XI*M**s-ET*N**s)/S
 return G1

from scipy.optimize import differential_evolution
def f(x):
 if x.ndim<2:x=x[:,None]
 s=x[0]
 vals=np.exp(x[1:])
 return test(len(s),s,45,vals.T)
bounds=[(1.0001,2),(-7,-.0001),(-8,-.0001),(0,6),(-10,10),(-7,-.00001),(-10,10)]
for i in range(8):
 r=differential_evolution(f,bounds,popsize=16,maxiter=300,tol=1.e-8,seed=i,vectorized=True,updating="deferred",polish=False)
 print(r.fun,r.x,flush=True)
