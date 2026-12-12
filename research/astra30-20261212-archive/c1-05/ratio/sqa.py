from sqrob import *
from scipy.optimize import linprog
import scipy.sparse as sp
import warnings
warnings.filterwarnings("ignore")
# coordinates: four penalties h, four rewards p, optional y_{i4},y_{i5}, y45
E0=[(i,i) for i in S]+B
cases=[(0,2,None,.5),(0,4,None,.5),(0,4,(0,2),g0),(4,5,(0,2),.5),(4,5,None,.5),(0,None,None,None),(4,None,None,None),(4,None,(0,2),None)]
class Group:
 def __init__(self,case=0,cut=None,mode='high'):
  i,j,A,g=cases[case]
  self.pair=(i,j)
  self.g=g
  V=S+([T] if i==T or j in (T,U) else [])+([U] if j==U else [])
  def adj(k,l):
   k,l=sorted((k,l))
   if l<4:return (k,l) in E0
   return k!=l and not(l==T and A is not None and k not in A)
  E=E0+[(k,l) for k,l in combinations(V,2) if l>=4 and adj(k,l)]
  self.E=E
  self.n=n=len(E)+1+(1 if g is not None and mode=='high' else 0)
  unit=np.eye(n);self.one=one=unit[0]
  def var(k,l):
   if not adj(k,l):return np.zeros(n)
   return unit[1+E.index(tuple(sorted((k,l))))]*(-1 if k==l else 1)
  self.v=var
  self.zrows=np.array([[-var(k,l) if k==l else var(k,l) for l in S] for k in V])
  self.rs=np.array([[var(k,l)-t*one for l in S] for k in V])
  h=unit[1:5]; p=unit[5:9]
  self.h=h;self.p=p
  self.lines=[];self.names=[]
  def add(x,name=''):
   if not any(np.allclose(x,v,rtol=0,atol=1e-9) for v in []):self.lines.append(x);self.names.append(name)
  for a in h:add(2*one-a)
  for a,(k,l) in zip(p,B):
   add(a-.527*one);add(one-a)
   for u,v in [(1,2),(1,3),(2,1),(3,1),(2,2),(2,3),(3,2),(3,3),(4,4)]:
    add(one+(u*(u-1)/2)*h[k]+(v*(v-1)/2)*h[l]-u*v*a)
  for k,l in E[len(E0):]:
   a=var(k,l);add(one-a);add(10*one+a)
  for ext in set(V)-set(S):
   for k,l in B:
    if not adj(k,ext) or not adj(l,ext): continue
    for u,v in [(1,1),(1,2),(2,1)]:
     add(one+(u*(u-1)/2)*h[k]+(v*(v-1)/2)*h[l]-u*v*var(k,l)-u*var(ext,k)-v*var(ext,l))
  if j==U:
   for k in S:
    if adj(k,T):add(one-var(T,U)-var(k,U)-var(k,T))
   for k,l in B:
    if adj(k,T) and adj(l,T):add(one-sum(var(u,v) for u,v in combinations((k,l,T,U),2)))
  if j is not None:
   y=var(i,j)
   if case>0:add(y)
   if mode=='high':
    val=unit[-1]
    add((1-g)*y-val);add((1-2*g)*y+g*c0*one-val);add(val+one)
   else:val=one*((1-g)/2)
  else:val=0*one
  self.val=val
  if cut:
   for a in cut:add(a@unit[:9])
  self.L=np.array(self.lines)
  self.Z=np.stack([np.array([one,h[i],h[i^1],h[i^2]+h[i^3],sum(var(i,k) for k in [i^2,i^3]),sum(var(i^1,k) for k in [i^2,i^3])]) for i in S])
  self.theta=np.array([one,sum(h),sum(p)])
 def mat(self,a,b):
  i,j=self.pair
  Y=a*self.rs[i]+b*self.rs[j if j!=None else i]
  Z=np.einsum('ki,kmj->mij',Y,self.Z)
  Q=np.einsum('i,mj->mij',self.val-(a+b)*t*self.one,self.theta)
  return np.concatenate([Z,Q])
 def setup(self,addpsd=True):
  self.psd=addpsd
  n=self.n;L=self.L
  a,b=np.triu_indices(n);self.ab=(a,b)
  self.H=hp.Highs()
  for name,val in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('dual_feasibility_tolerance',1e-8),('primal_feasibility_tolerance',1e-8)]:self.H.setOptionValue(name,val)
  self.H.addVars(len(a),np.full(len(a),-hp.kHighsInf),np.full(len(a),hp.kHighsInf))
  self.H.changeColBounds(0,1.,1.)
  ll=np.vstack((self.one,L))
  q,r=np.triu_indices(len(ll))
  mat=ll[q[:,None],a]*ll[r[:,None],b]+ll[q[:,None],b]*ll[r[:,None],a]*(a!=b)
  mat=sp.csr_matrix(mat)
  self.H.addRows(len(q),np.zeros(len(q)),np.full(len(q),hp.kHighsInf),mat.nnz,mat.indptr,mat.indices,mat.data)
 def lower(self,obj,tol=1e-7):
  a,b=self.ab
  c=-obj[a,b]-obj[b,a]*(a!=b)
  for _ in range(12):
   v,opt,d=optimize(self.H,c)
   if v is None:
    self.H.clearSolver();v,opt,d=optimize(self.H,c)
    if v is None:return None
   xx=np.zeros_like(obj)
   xx[a,b]=opt;xx[b,a]=opt
   if not self.psd or -v<tol:return xx
   vals,vec=np.linalg.eigh(xx)
   if vals[0]>-1e-5:return xx
   for l in np.where(vals<-.00001)[0][:4]:
    h=vec[:,l]
    self.H.addRow(0.,hp.kHighsInf,len(a),np.arange(len(a)),h[a]*h[b]*(1+(a!=b)))
  return xx
 def witness(self,w,a=1.,b=1.,tol=1e-6):
  mats=self.mat(a,b)
  xx=self.lower(np.einsum('i,ijk->jk',w,mats),tol)
  if xx is None:return None
  vec=np.einsum('ijk,jk->i',mats,xx)
  return w@vec,vec,xx
if __name__=='__main__':
 for case in range(5):
  f=Group(case)
  f.setup()
  print(case,f.L.shape,f.H.getNumRow(),flush=True)
  for w in [np.array([.04,0,0,0,0,0,.84,0,0]),np.array([.15,-.08,0,0,0,0,2,0,-.5])]:
   val,vec,xx=f.witness(w)
   print(round(val,5),xx[0,:9].round(4),flush=True)
