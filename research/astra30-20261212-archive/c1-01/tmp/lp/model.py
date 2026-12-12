import numpy as np
from collections import defaultdict
from itertools import combinations_with_replacement as cwr,product
from scipy.optimize import linprog,OptimizeWarning
from scipy.sparse import coo_matrix
import warnings
warnings.simplefilter('ignore',OptimizeWarning)
class LP:
 def __init__(self):
  self.n=0; self.eq=defaultdict(Counter);self.ub=defaultdict(Counter); self.rhs={}
 def var(self):
  self.n+=1;return self.n-1
 def vars(self,shape):
  z=np.arange(self.n,self.n+np.prod(shape)).reshape(shape);self.n+=int(np.prod(shape));return z
 def con(self,k,terms,b=0,ub=False):
  row=(self.ub if ub else self.eq)[k]; self.rhs[k]=b
  for i,c in terms: row[i]+=c
 def mat(self,rows):
  z=[(j,i,v) for j,row in enumerate(rows.values()) for i,v in row.items() if abs(v)>1.e-11]
  a,b,c=zip(*z)
  return coo_matrix((c,(a,b)),(len(rows),self.n)).tocsr(),np.array([self.rhs[k] for k in rows])
 def solve(self,objective=[]):
  c=np.zeros(self.n)
  for i,k in objective:c[i]+=k
  E,f=self.mat(self.eq);G,h=self.mat(self.ub)
  return linprog(c,G,h,E,f,method='highs-ipm',options={'maxiter':300,'threads':1,'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-8})
from collections import Counter
ystar=1.4638772269613257;u=ystar/3
r0=.5063798808123469;b0=.4531929588139634;la0=1.8873274752924472;T0=5.09781911
s0=(.48282512-.294532)/2;H0=(.58222181-(.48282512+.294532)/2)/s0
def grid(H=H0,n=1,pure=False):
 if pure:return [-1.,0.,1.,H]
 f=[i/n for i in range(-n,int(n*H+1.e-6)+1)]
 return np.array(sorted(set(round(x,13) for x in f+[H,H/3]+[H-x for x in f if x>=0 and H-x>=-1])))
def mk(H=H0,s=s0,la=la0,b=b0,r=r0,T=None,f=None,anchor=None,extra=None):
 # b and r centered at feasible boundary
 if f is None:f=grid(H)
 q=b+s*(np.array(f)-H/3)
 M=q[-1];L=q[0];F=3*b-L;t=(3*b-M)/2
 if T is None:T=(F-1)/(2*r-1)
 k=la*la/T
 N=len(q); I=range(N);A=N-1; Z=0;tol=1.e-7
 triples=[b0 for b0 in cwr(I,3) if abs(sum(q[i]for i in b0)-3*b)<tol]
 lp=LP();v=lp.vars
 p,nu=v((2,N));V=(p,nu)
 pi=v((len(triples),))
 # G0,G1 types of independent pp, pnu, nunu. g=1 edge moments
 PP,PN,NN=v((3,2,N,N))
 for g in range(2):
  for i,j in cwr(I,2):
   for x,R in enumerate([PP,NN]):
    if i<j: lp.con(('sy',x,g,i,j),[(R[g,i,j],1),(R[g,j,i],-1)])
 for i in I:
  for j in I:
   for c,B in enumerate([PP,PN,PN.transpose(0,2,1),NN]):
    if q[i]+q[j]>F+tol or (i==j==Z and T>la+tol):
     lp.con(('zero',c,i,j),[(B[1,i,j],1)])
   for g in range(2):
    for idx,(B,C) in enumerate([(PN,PP),(NN,PN.transpose(0,2,1))]):
     bound=T
     if i==Z and g==1:bound=k
     if i==Z and g==0:lp.con(('costmin',j,idx),[(B[g,i,j],-1),(C[g,i,j],k)],ub=True)
     lp.con(('pr',idx,g,i,j),[(B[g,i,j],1),(C[g,i,j],-bound)],ub=(j!=Z))
    if g or q[i]+q[j]<2*t-tol:
     sg=2*g-1
     lp.con(('kkt',g,i,j),[(NN[g,i,j],sg),(PP[g,i,j],-la*la*sg)],ub=True)
   if i==Z:
    for jx,B in enumerate([PP,PN]):
     C=[PN.transpose(0,2,1),NN][jx]
     for g in range(2):lp.con(('Zt',g,jx,i,j),[(C[g,i,j],1),(B[g,i,j],-T)])
  for h,B in enumerate([PP,PN,PN.transpose(0,2,1),NN]):
   m=V[h//2][i];d=q[i] if h%2 else r
   mean=b if h%2 else r
   lp.con(('edge',h,i),[(B[1,i,j],1) for j in I]+[(m,-d)])
   lp.con(('sum',h,i),[(B[g,i,j],1) for g in range(2) for j in I]+[(m,-1)])
   lp.con(('avg',h,i),[(B[g,i,j],q[j]-mean) for g in range(2)for j in I])
   if anchor:
    for j in I:
     if j in anchor:
      value=anchor[j][h%2]
      if value is not None:lp.con(('anch',h,i,j),[(B[g,i,j],1)for g in range(2)]+[(m,-value)])
  lp.con(('marg',i),[(pi[l],T0.count(i)/3.)for l,T0 in enumerate(triples)]+[(nu[i],-1)])
 for h,x in enumerate(V):
  lp.con(('total',h),[(i,1)for i in x],1)
 lp.con('z0',[(p[Z],-1)],-(2*r-1),ub=True)
 lp.con("alphalo",[(nu[A],-1)],1/3.-M,ub=True)
 if 2*M>F+tol:
  lp.con("alphahi",[(nu[A],1)],1/3.,ub=True)
  lp.con("pahi",[(p[A],1)],1-r,ub=True)
 # add possible mutual moment using distribution on adjacent sample
 for v in I:
  for h,B in enumerate([PN,NN]):
   for g,j in product(range(2),I):lp.con(('Y',v,h,g,j),[(B[g,v,j],-3)])
   lp.con(('Zv',v,h), [(B[1,v,0],-1)])
 for l,tr in enumerate(triples):
  for h in range(2):
   lp.con(('tv',l,h),[(pi[l],-1)])
   lp.con(('qv',l,h),[(pi[l],-(b if h else r))])
   for z,i in enumerate(tr):
    lp.con(('nd',l,h,z),[(pi[l],-(q[i] if h else r))])
   if anchor:
    for i,kv in anchor.items():
     if kv[h] is not None:lp.con(('vt',l,h,i),[(pi[l],-kv[h])])
  for v in I:
   for mask in product(range(2),repeat=3):
    if any(mask[z] and q[v]+q[i]>F+tol for z,i in enumerate(tr)): continue
    if any(q[v]>q[tr[z]]+tol and mask[(z+1)%3] and mask[(z+2)%3] for z in range(3)):continue
    if Z in tr and mask[tr.index(Z)] and v==Z and T>la+tol:continue
    x,y=lp.vars((2,))
    cap=k if Z in tr and mask[tr.index(Z)] else T
    lp.con(('Yt',x),[(y,1),(x,-cap)],ub=(v!=Z))
    if Z in tr and not mask[tr.index(Z)]:lp.con(('Ytl',x),[(y,-1),(x,k)],ub=True)
    for h,vid in enumerate((x,y)):
     for name,z in [('tv',1),('qv',q[v])]:lp.eq[(name,l,h)][vid]+=z
     if anchor and v in anchor and anchor[v][h] is not None:lp.eq['vt',l,h,v][vid]+=1
     for z,i in enumerate(tr):
      if mask[z]:lp.eq['nd',l,h,z][vid]+=1
      lp.eq['Y',v,h,mask[z],i][vid]+=1
      if i==Z and mask[z]:lp.eq['Zv',v,h][vid]+=1/3
 return lp,(p,nu,pi),triples,q,(PP,PN,NN)
def show(problem,mode=0,full=False):
 lp,(p,nu,pi),tr,q,pr=problem
 ob=[] if mode==0 else mode(p,nu,pi)
 result=lp.solve(ob)
 if not result.success:
  print('FAIL',lp.n, result.status,flush=True);return
 x=result.x
 print('OK',lp.n,'obj',round(result.fun,6),'A,Z',np.round(x[[p[-1],nu[-1],p[0],nu[0]]],5),flush=True)
 if full:
  print(np.round(np.column_stack((q,x[p],x[nu],x[nu]/np.maximum(x[p],1e-9))),6))
  print([(t,round(x[v],5))for v,t in zip(pi,tr) if x[v]>1e-6])
 return x
if __name__=='__main__':
 for H,n,pure in [(H0,1,True),(H0,1,False),(2,2,False),(H0,2,False)]:
  f=grid(H,n,pure)
  print(f,flush=True)
  p=mk(H=H,f=f)
  show(p,lambda a,b,c:[(a[-1],1)],True)

