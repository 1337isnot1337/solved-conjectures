from curve import *
from scipy.optimize import linprog
def create(s,t):
 C,o,v=mat(s);x=np.cumsum(t);n=len(s)+2
 a=H(C,x);G,he,l,d=a;keep=o[:,-1]>1
 if max(d[keep])>1-1e-8:return None
 C=C[keep];w=C*np.exp(1j*np.r_[0,x]);p=w/w.sum(axis=1)[:,None]
 e=-p.imag[:,1:];p1=p[:,1:]
 hh=(p1[:,:,None]*p1[:,None,:]).real-p1.real[:,:,None]*np.eye(n-2)[None,:,:]
 weights=p.real
 # unit norms log s, linear transform
 T=np.tri(len(s))*2*np.tan(t/2)
 return e@T,np.einsum('ji,ajk,kl->ail',T,hh,T),weights,o[keep]
def testlp(s,t,verbose=False):
 c=create(s,t)
 if c is None:return
 e,hh,l,o=c; n=len(s);m=len(o)
 A=np.r_[e.T,np.ones((1,m))];b=np.r_[np.zeros(n),1]
 rows=-l.T.copy(); z=np.zeros(n+1);sol=None
 def lp(cost):return linprog(cost,rows,z,A,b,method='highs',options=dict(threads=1))
 def hj(q):return np.einsum('aij,i,j->a',hh,q,q)
 qs=[np.array(s)]
 q0=qs[0]; val=lp(hj(q0))
 if not val.success:return -1,0
 first=val.fun
 if first>1e-7:return 1,first
 for i in range(75):
  sol=lp(np.zeros(m))
  if not sol.success:return 2,i
  h=np.einsum('aij,a->ij',hh,sol.x)
  a,v=np.linalg.eigh(h)
  if a[-1]<1.e-7:
   if verbose:print('no universal',s,np.round(t,4),'eig',a,'weights',[(o[j,:2].tolist(),round(b,4)) for j,b in enumerate(sol.x) if b>1.e-6],flush=True)
   return 3,a[-1]
  for k in np.where(a>1e-7)[0]:
   q=v[:,k]
   rows=np.r_[rows,hj(q)[None,:]];z=np.r_[z,0]
 return 4,a[-1]
if __name__=='__main__':
 np.random.seed(234)
 for n in range(4,11):
  c=Counter()
  for j in range(200):
   s=tuple(np.random.choice([-1,1],size=n-2));t=np.random.rand(n-2)+.1;t*=np.random.uniform(.95,pi)/sum(t)
   if len(set(s))==1 or max(t)>=pi/3: continue
   r=testlp(s,t,c[3]==0)
   if r is not None:c[r[0]]+=1
   if sum(c.values())>=20:break
  print(n,c,flush=True)
