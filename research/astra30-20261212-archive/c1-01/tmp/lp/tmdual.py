from mtest4 import *
from scipy.optimize import differential_evolution as de
def dt(a,b,d,e,s,z):
 p,u,g,v0,w0,xs,xb,ew,F,zz,A=[z[k] for k in ('p','u','g','v0','w','xs','xsum','ew','F','z','A')]
 w=(A-u*s)/g
 a0=zz+s*(1-a*a);c=s*(1-a)*(1-b)
 return w*((a0-g)*(1-d*d)-g*e*e-c*(1-d)*(1-e))-a0*v0-s*u*b*b-zz*u-(.5-p)**2
def dt1(x,z):
 a,b,s=x;s*=min(z['F'],z['A']/z['u'])
 p,u,g,v0,zz,A=[z[k] for k in ('p','u','g','v0','z','A')]
 w=(A-u*s)/g
 a0=zz+s*(1-a*a);c=s*(1-a)*(1-b)
 m=a0-g
 N=2*c
 if N>=4*min(m,g):delta=min(m,g)
 else:delta=(8*m*g*N-(m+g)*N*N)/(16*m*g-N*N)
 return -(w*(m-delta)-a0*v0-s*u*b*b-zz*u-(.5-p)**2)
if __name__=='__main__':
 for fname in ['post2','last-gscan']:
  ar=np.loadtxt(fname)
  opt=model(ar)
  if fname=='last-gscan':ar=ar[np.argsort(np.where(opt['base']>=0,opt['mx'],-1))[-6:]]
  for j,x in enumerate(ar):
   z={k:q[0]for k,q in model(x[None,:]).items() if hasattr(q,'shape') and len(q.shape)==1}
   e1=z['ew'];e0=z['spill']/(1+x[0])
   sol=de(dt1,[(0,1)]*3,args=(z,),tol=.001,maxiter=75,seed=j,popsize=5,polish=True)
   s=sol.x[2]*min(z['F'],z['A']/z['u'])
   print(j,'J,G,err0/1,spare,a,b,s',np.round([x[3],z['G'],z['error'],e1*(1-z['D']-z['xsum']),sol.fun,*sol.x[:2],s],7),flush=True)

