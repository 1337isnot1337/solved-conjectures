from gsq import *
from itertools import product
from scipy.optimize import linprog
import warnings
warnings.filterwarnings("ignore")
def direct(x,detail=False):
 h=x[1:5]
 p=x[5:]
 E=[(0,2),(0,3),(1,2),(1,3)]
 Z=-np.diag(h)
 for (i,j),y in zip(E,p):Z[i,j]=Z[j,i]=y
 cs=[]; ds=[];mx=[]
 for i in range(4):
  other=[2,3] if i<2 else [0,1]
  a,b=other
  for j in other:
   y=Z[i,j]
   for u,v in [(1,1),(2,1),(3,1),(3,2),(2,2)]:
    rhs=1-u*v*y+u*(u-1)*h[i]/2+v*(v-1)*h[j]/2
    if u!=v or i<j:
     row=np.zeros(4);row[i]=u;row[j]=v;cs.append(row);ds.append(rhs)
  cs.append(np.eye(4)[i]);ds.append(1)
 C=np.array(cs);D=np.array(ds)
 V=Z.copy()
 opt=dict(threads=1,parallel=False)
 for k in range(12):
  r=linprog(np.r_[np.zeros(4),1],np.c_[V,-np.ones(len(V))],np.zeros(len(V)),A_eq=[[1,1,1,1,0]],b_eq=[1],bounds=[(0,None)]*4+[(None,None)],options=opt)
  w=r.x[:4]
  out=[]
  for I in [list(range(4))]+[list(d) for d in E]:
   R=~(C[:,sorted(set(range(4))-set(I))]>0).any(axis=1)
   a=linprog(-w[I],C[R][:,I],D[R],bounds=[(None,None)]*len(I),options=opt)
   if -a.fun>r.fun+1e-6:
    u=np.zeros(4);u[I]=a.x;out.append(u)
  if not out:break
  V=np.vstack((V,out))
 if detail:print(w.round(4),r.fun,np.c_[V,-r.ineqlin.marginals][np.array(-r.ineqlin.marginals)>1e-6].round(4))
 return r.fun
if __name__=='__main__':
 ans=[]
 taken=set()
 for x in sorted(V,key=lambda x:-x[5:].sum()):
  name=tuple(sorted(x[5:]))+tuple(sorted(x[1:5]))
  if name in taken:continue
  taken.add(name)
  a=direct(x)
  ans.append((x[5:].sum(),a,x))
  if a>1/7+1e-6 and sum(u[1]>1/7+1e-6 for u in ans)<10:
   print('bad',round(x[5:].sum(),4),np.round(x,4),flush=True);direct(x,True)
 print('badcount',sum(x[1]>1/7+1e-6 for x in ans),len(taken))
