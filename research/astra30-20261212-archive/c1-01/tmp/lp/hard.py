from fine import *
from aug import *
def gen(h=H,s=S,t=T,al=.30,e=.005,flags='o',omit=(),tricks=('z','a'),la=la,relax=0.,f=None):
 r=.5+(.5-u)/la+relax;b=u-la*(r-u)
 if f is None:f=glitch(h,e)
 G,K,rec,qq=aug(f,H=h,s=s,T=t,alpha=al,flags=flags,omit=omit,la=la,r=r,b=b)
 rows=[]
 if 'z' in tricks:rows.append([-int(v==0)+2*r-1 for v,ts,ms,g in rec])
 if 'a' in tricks:rows.append([int(v==len(f)-1)-1+r for v,ts,ms,g in rec])
 if 'm' in tricks:
  for k in range(len(f)):
   if qq[k]>(3*b-qq[0])/2:rows.append([int(v>=k)-1+r for v,ts,ms,g in rec])
 return G,K,rec,qq,sp.csr_matrix(np.array(rows))
def chk(prob,verbose=True,detail=False):
 G,K,rec,q,F=prob; m,n=G.shape
 E=sp.vstack((G,np.ones(n)),format='csc')
 obj=np.ones(n)
 z=linprog(obj,A_eq=E,b_eq=np.r_[np.zeros(m),1.],A_ub=F,b_ub=np.zeros(F.shape[0]),options={'threads':1,'maxiter':12000,'dual_feasibility_tolerance':1.e-8,'primal_feasibility_tolerance':1.e-8})
 if verbose:print('primal',z.status,z.nit,m,n,flush=True)
 if z.status:return z
 X=z.x; cols=np.array([[v,g] for v,_,_,g in rec])
 p1=np.bincount(cols[:,0].astype(int),weights=X,minlength=len(q));n1=np.bincount(cols[:,0].astype(int),weights=X*cols[:,1],minlength=len(q))
 if detail:print(np.round(np.column_stack([q,p1,n1,n1/np.maximum(1e-9,p1)]),5))
 return z
if __name__=='__main__':
 for ep in [.005,.045,.0005]:
  for flags in ['','o','f','d','msofd']:
   print(ep,flags,end=' ',flush=True)
   chk(gen(e=ep,flags=flags))
