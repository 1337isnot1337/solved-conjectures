import time,sys,os
from g import *
import cvxpy as cp
from split import *
from joint import *
from moments import *
def sd(m,b=96,cap=27,mode=0,vs=None,options=None):
 st=time.time()
 eq,ie,cls,deg=constraints(m,b,cap);off=N+len(cls);nv=off+len(deg)
 u0=nv; e,i=setup_joint(cls,nv);eq+=e;ie+=i;nv+=3;
 if os.getenv("SPL"):addrows,values=splitrows(cls,nv);eq+=addrows;nv+=len(values)
 if os.getenv("CAP"):impose(ie,m,b,[float(v)if v!="-"else None for v in os.getenv("CAP").split()])
 Ae,be=mat(eq,nv);Ai,bi=mat(ie,nv)
 y=cp.Variable(nv)
 x=cp.multiply(np.r_[solution(m,b),np.ones(nv-N)],y)
 mask=np.ones(len(ie),bool) if mode>=2 else np.array([len(d)<5 for d,r in ie])
 ineq=[Ae@x==be,Ai[mask]@x<=bi[mask],y>=0]
 ineq+=jointgrams(x,cp)
 sol=solution(m,b)
 for sh,n,p,G in thin(m,b):
  if mode==0 and len(sh)>2:continue
  if mode<3 and len(sh)>3:continue
  ineq.append(cp.reshape(G@x[:N],(p,p),order='C')>>0)
 print('setup',m,b,cap,mode,len(ineq),time.time()-st,flush=True)
 obj=cp.Minimize(x[N]*100)
 L=cp.Problem(obj,ineq)
 kw=dict(solver='CLARABEL',max_iter=65,tol_gap_abs=1e-6,tol_gap_rel=1e-6,tol_feas=1e-7,max_threads=1)
 if options:kw.update(options)
 try:
  L.solve(verbose=True,**kw)
 except Exception as e:print('solver',e)
 print('total',m,L.status,L.value,time.time()-st,flush=True)
 if y.value is None:return
 X=x.value
 def layout(u,v):
  return sum(X[N+j]for j,(d,w) in enumerate(cls) if (w&15).bit_count()==u and (w>>4).bit_count()==v)
 print(np.rint(np.array([[layout(u,v)*15400 for v in range(4)] for u in range(5)])))
 print('degrees',[(t,round(float(g),2)) for t,g in zip(deg,X[off:u0]) if g>1e-4],flush=True)
 print("moments",readmom(X))
 np.save('con%d_%d.npy'%(m,mode),X)
if __name__=='__main__': sd(*map(int,sys.argv[1:]))
