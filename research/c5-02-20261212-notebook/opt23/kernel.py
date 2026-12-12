import plcache as pl
from plcache import np,note,Path
import sys,math
from scipy.optimize import linprog
def get():
 f=Path('kernel.npz')
 if f.exists():
  q=np.load(f);return q['A'],q['H']
 G,c,w=pl.G,pl.c,pl.w
 A=[]
 I=(pl.E(0,1)==0)
 for i in range(7):
  if i:I&=(pl.E(0,i+1)*pl.E(1,i+1)>0)
  A.append(np.bincount(c[I],minlength=pl.D)/w)
 H=np.zeros((6,6,pl.D))
 t=(pl.E(0,1)==0)&(pl.E(0,2)==0)&(pl.E(1,2)>0)
 g=G[t];y=c[t]
 for i in range(6):
  for j in range(min(5-i,i)+1):
   z=np.ones(len(g),bool)
   for l in range(3,3+i+j):
    z&=(pl.E(0,l,g)*pl.E(1 if l<3+i else 2,l,g)>0)
   H[i,j]=H[j,i]=np.bincount(y[z],minlength=pl.D)/w
 A=np.array(A)
 np.savez(f,A=A,H=H)
 return A,H
def normalized(x,p):
 A,H=get();x=x[-pl.D:]
 m=(A@x)/p**np.arange(7)
 k=H@x/p**np.add.outer(np.arange(6),np.arange(6))
 print('mom',m.round(7))
 print('edge',k.round(6))
 print('resid',np.max(abs((m[:-1]-m[1:])*p-k[:,0])))
 return m,k
def lp(m,k,p,L=24,b=.08):
 # symmetric rows of C times inter-class weights, extra A_L
 H=[(i,j) for i in range(L+1) for j in range(i+1) if i+j<=L]
 n=len(H)+1
 basis=np.eye(n)
 C=np.zeros((L+1,L+1,n))
 for z,(i,j) in enumerate(H):C[i,j]=C[j,i]=basis[z]
 D=C.sum(1)
 A=np.vstack([np.arange(1,L+1)[:,None]*D[1:]/np.arange(L,0,-1)[:,None],basis[-1]])
 M=(D+A)/p

 # include cL edge? if Y sees all roots, Z has none, C_L0 possible yes
 def falling(r):
  return np.array([math.perm(i,r) for i in range(L+1)],float)
 B=[];y=[]
 for i in range(7):
  B.append(falling(i)@M/math.perm(L,i));y.append(m[i])
 for i in range(6):
  for j in range(min(5-i,i)+1):
   B.append(np.einsum('i,j,ijk->k',falling(i),falling(j),C)/math.perm(L,i+j));y.append(k[i,j])
 B=np.array(B);y=np.array(y)
 cuts=[]
 rng=np.random.default_rng(234)
 for ep in range(40):
  sol=linprog(np.zeros(n),A_eq=B,b_eq=y,A_ub=-np.array(cuts) if cuts else None,b_ub=np.full(len(cuts),-2*b) if cuts else None,method='highs',options={'primal_feasibility_tolerance':1.e-8})
  if not sol.success:note('LP',ep,sol.message);return
  x=sol.x;hc=C@x;ha=A@x
  s=rng.integers(2,size=(512,L+1))*2.-1.
  for t in range(10):
   old=s.copy()
   for i in rng.permutation(L+1):
    v=ha[i]+s@hc[i]-s[:,i]*hc[i,i]
    s[:,i]=np.where(v>0,-1.,1.)
   if np.array_equal(old,s):break
  s=np.unique(s,axis=0)
  a=(1.+s[:,:,None]*s[:,None,:]).reshape(len(s),-1)@C.reshape(-1,n)+2*(1+s)@A
  sc=a@x
  note('LP',ep,len(s),sc.min()*.5)
  ok=sc<2*b-1.e-7
  if not np.any(ok):
   print('mass',np.round(M@x,4),'lowest',s[np.argmin(sc)]);return
  cuts.extend(a[ok])
if __name__=='__main__':
 p=float(sys.argv[2])
 m,k=normalized(np.load(sys.argv[1]),p)
 lp(m,k,p,int(sys.argv[3]))
