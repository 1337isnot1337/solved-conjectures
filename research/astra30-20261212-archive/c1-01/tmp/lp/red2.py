from exact import *
from itertools import combinations_with_replacement as cwr,product
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from collections import defaultdict,Counter
def setup(f,H=H,s=S,b=b,r=r,la=la,T=T,alpha=1/3,omit=(),tol=1.e-9,strong=0):
 q=b+s*(np.array(f)-H/3);A=len(f)-1;N=len(f);I=range(N)
 M=q[A];L=q[0];F=3*b-L;k=la*la/T
 triples=[t for t in cwr(I,3) if abs(sum(q[i]for i in t)-3*b)<tol]
 R=defaultdict(Counter);records=[]
 for v in I:
  for t in triples:
   for mask in product(range(2),repeat=3):
    if any(mask[z] and q[v]+q[i]>F+tol for z,i in enumerate(t)):continue
    if any(q[v]>q[t[z]]+tol and mask[(z+1)%3] and mask[(z+2)%3] for z in range(3)):continue
    if 0 in t and mask[t.index(0)] and v==0 and T>la+tol:continue
    if any(t[z]==t[z+1] and mask[z]>mask[z+1]for z in range(2)):continue
    top=k if 0 in t and mask[t.index(0)] else T
    bot=k if strong&1 and 0 in t and not mask[t.index(0)] else 0
    for g in [T] if v==0 else [bot,top]:
     col=len(records);records.append((v,t,mask,g))
     R['row',v][col]=sum(mask)-3*q[v]
     R['nrow',v][col]=g*(sum(mask)-3*q[v])
     R['at',v][col]=t.count(A)-3*alpha
     R['mass',v][col]-=3*g
     if strong&2:R["nat",v][col]=g*(t.count(A)-3*alpha)
     for m,i in zip(mask,t):
      R['mass',i][col]+=1
      R['reg',i][col]+=m-r
      if v!=i:
       R['pair',min(v,i),max(v,i)][col]+=g*(1 if i>v else -1)
       R['adj',min(v,i),max(v,i)][col]+=m*g*(1 if i>v else -1)
 K=[k for k in R if k[0]not in omit]
 i,j,x=zip(*[(i,j,x)for i,k in enumerate(K) for j,x in R[k].items() if abs(x)>1e-11])
 G=coo_matrix((x,(i,j)),(len(K),len(records))).tocsr()
 return G,K,records,q
def dual(prob,show=True,exact=False,printdual=True):
 G,K,rec,q=prob
 # min l1 s.t. G.T y >=1
 m,n=G.shape
 import scipy.sparse as sp
 A=sp.hstack((-G.T,G.T),format='csc')
 z=linprog(np.ones(2*m),A_ub=A,b_ub=-np.ones(n),options={'threads':1,'maxiter':5000,'dual_feasibility_tolerance':1.e-8,'primal_feasibility_tolerance':1.e-8})
 if show:print(z.status,z.fun,z.nit,m,n,flush=True)
 if z.status:return None
 y=z.x[:m]-z.x[m:]
 if exact:y=y/np.max(abs(y))
 if printdual:
  for tag in dict.fromkeys(k[0]for k in K):
   print(tag,{k[1:]:round(x,6) for k,x in zip(K,y) if k[0]==tag and abs(x)>1e-8})
 return y
if __name__=='__main__':
 for H0,s1,T1,alp in [(2,.095,4.4128,.3),(H,S,T,1/3),(H,S,T,.3)]:
  print(H0,s1,T1,alp)
  f=grid(H0,n=1);prob=setup(f,H=H0,s=s1,T=T1,alpha=alp)
  print(prob[-1])
  dual(prob,exact=True)

