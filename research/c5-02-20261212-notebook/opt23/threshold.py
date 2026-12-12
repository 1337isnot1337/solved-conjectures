from kernel import *
import scipy.sparse as sp
from scipy.optimize import linprog
def lp(m,k,p,T=44,mode=0):
 H=[(i/T,j/T) for i in range(T) for j in range(i+1) if i+j<=T]
 u,v=np.array(H).T
 sym=lambda f: (f(u,v)+f(v,u))/2
 B=[]; y=[]
 for i in range(6):
  for j in range(min(i,5-i)+1):
   B.append(np.r_[sym(lambda a,b:a**i*b**j),0])
   y.append(k[i,j])
 B.append(np.r_[sym(lambda a,b:1./(1-a)/p),1.]);y.append(m[0])
 B=np.array(B);y=np.array(y)
 t=(np.arange(0,T//2+1)+.25)/T
 h=(u<=t[:,None]);g=(v<=t[:,None])
 rows=(h==g).astype(float)+h*(u/(1.-u))+g*(v/(1.-v))
 if mode:
  f=np.maximum(0.,1.-np.abs(t[:,None]-u)*T/mode)
  print(f.shape)
 a=linprog(np.r_[np.zeros(len(y)),0.] if False else np.r_[np.zeros(B.shape[1]),-1.],A_ub=np.c_[-rows,np.zeros(len(t)),np.ones(len(t))],b_ub=np.zeros(len(t)),A_eq=np.c_[B,np.zeros(len(B))],b_eq=y,method='highs',options={'primal_feasibility_tolerance':1.e-9,'dual_feasibility_tolerance':1.e-9})
 if a.success:
  w=-a.ineqlin.marginals
  print('loss',-a.fun,'weights',np.c_[t[w>1.e-7],w[w>1.e-7]].round(5).tolist())
  print('costs',-a.eqlin.marginals)
  print('support',[(round(z,3),round(q,3),round(a.x[i],5)) for i,(z,q) in enumerate(H) if a.x[i]>1.e-7])
 else:print(a.message)
if __name__=='__main__':
 p=float(sys.argv[2])
 m,k=normalized(np.load(sys.argv[1]),p)
 for L in sys.argv[3:]:lp(m,k,p,int(L))
