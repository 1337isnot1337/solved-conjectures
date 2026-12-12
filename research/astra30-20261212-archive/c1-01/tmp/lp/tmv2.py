from tmdual import *
def vh(x,t):
 z={k:q[0]for k,q in model(x[None,:]).items() if hasattr(q,'shape') and len(q.shape)==1}
 l,v,d,J,C,h=x[:6]
 M,P,L,r,e,b,G,T,k=[z[y]for y in 'M P L r e b G T k'.split()]
 p=t*r+P;D=t*r+M;u=(M-L)/2;g=G/2;zz=t*e+d;v0=u-zz
 A=(t*(r*d-e*M)+M-b-J*M+J*zz)/2-zz*u
 c=zz*u+(.5-p/(t+1))**2*(t+1)**2
 def opt(xx):
  a,bi,sc=xx
  s=A*sc/u
  w=(A-u*s)/g
  a0=zz+s*(1-a*a);c=s*(1-a)*(1-bi)
  m=a0-g; N=2*c
  if N>=4*min(m,g):delta=min(m,g)
  else:delta=(8*m*g*N-(m+g)*N*N)/(16*m*g-N*N)
  return -(w*(m-delta)-a0*v0-s*u*bi*bi-p*zz/2+A)
 sol=de(opt,[(0,1)]*3,tol=.0001,maxiter=45,popsize=4,seed=49,polish=True)
 return sol.fun/(t+1)**2
if __name__=='__main__':
 for j,x in enumerate(np.loadtxt('post2')):
  print('row',j, np.round([vh(x,t) for t in [.001,.25,.5,1,1.5,x[0],2.5,3.5,6.,20.,200]],6),flush=True)

