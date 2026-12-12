from bins2 import *
omit='z A price pair rv'.split()
def cert0(pr,show=True):
 (E,f,e),(G,h,g),rec,bn=pr
 # p norm exactly1. find l1 low-norm cone dual - p
 import scipy.sparse as sp
 rows=[i for i,z in enumerate(e) if z!=('p',)]
 names=[e[i]for i in rows]
 E1=E[rows,:].tocsr();n=E1.shape[0]
 b=-np.ones(len(rec));A=sp.hstack((-E1.T,E1.T,-G.T),format='csc')
 z=linprog(np.ones(2*n+len(g)),A_ub=A,b_ub=b,options={'threads':1,'maxiter':5000,'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-8})
 print(z.status,z.fun,z.nit,len(rec),flush=True)
 if z.status:return
 y=z.x[:n]-z.x[n:2*n];nms=names+g;y=np.r_[y,z.x[2*n:]]
 x=y/max(abs(y))
 if show:
  for key in dict.fromkeys(k[0]for k in nms):
   print(key,{k[1:]:round(v,6) for k,v in zip(nms,x) if k[0]==key and abs(v)>1e-7})
 return x,nms
if __name__=='__main__':
 for mult in [.99,1.03]:
  z=bins(H=H,T=T*(.98 if mult<1 else 1.03),s=S*mult,typ=6,alpha=1/3,flags='xcDX',omit=omit)
  cert0(z)
