from hmcheck import *
import scipy.sparse as sp
from scipy.optimize import linprog
from collections import defaultdict
class Model:
 def __init__(self,C):
  self.C=C
  self.t=t=(C.n-9)//3;self.mult=m=C.n*(C.n-1 if C.L>2 else 1)
  n=C.n
  names={};bounds=[];eq=[];le=[]
  def ix(k,lo=0.,hi=1.):
   if k in names:return names[k]
   names[k]=len(names);bounds.append((lo,hi));return len(names)-1
  # Variables are probabilities averaged over permutations preserving the two reference colours
  z=ix((),1.,1.)
  T={}
  for k in C.entries(3,0):
   x,_=C.blades(k)
   T[k]=ix(k,float(C.forced(x)))
  self.T=T
  def incidence(a,b,cols,kind):
   rows={}
   for p in C.entries(a,b):
    x,y=C.blades(p)
    target=T[C.canon(x)]if kind else z
    rows[p]=[(target,-3.)]
   for p,i in cols.items():
    for f in C.delete(p,kind):
     rows[f].append((i,C.depth(p)/C.depth(f)))
   eq.extend(rows.values())
  incidence(2,0,T,False)
  sel={}
  for k in C.entries(3,3):
   x,y=C.blades(k);r=C.canon(y,x);p=T[C.canon(x)];q=T[C.canon(y)]
   if x==y or C.forced(y):i=p
   elif C.forced(x):i=q
   else:
    i=ix(min(k,r))
    if k<=r:
     le.append([(i,1.),(p,-1.)])
     if p!=q:le.append([(i,1.),(q,-1.)])
     le.append([(p,1.),(q,1.),(z,-1.),(i,-1.)])
   sel[k]=i
  incidence(3,2,sel,True)
  self.pairs=sel;self.K=get(C,False)
  self.w=np.array([1.]+[m*0.+C.depth(p)*v for a,b,v in ((3,0,t/comb(n,3)),(3,3,t*(t-1)/(comb(n,3)*comb(n-3,3))))for p in C.view(a,b)])
  self.j=np.array([z]+[T[p]for p in C.view(3,0)]+[sel[p]for p in C.view(3,3)],int)
  self.d1=1+len(C.view(3,0))
  def mat(rows):
   u=[];v=[];w=[]
   for j,row in enumerate(rows):
    for i,s in row:u.append(j);v.append(i);w.append(s)
   return sp.csr_matrix((w,(u,v)),shape=(len(rows),len(names)))
  self.eq=mat(eq);self.le=mat(le);self.bounds=bounds
  self.names=names
  print('model',C.base,len(names),self.eq.shape,self.le.shape,flush=True)
 def weights(self,v,alpha,b=None):
  if b is None:b=v*alpha
  x=self.K;d=self.d1
  a=np.zeros(len(x))
  a[0]=v@x[0]@v
  a[1:d]=((x[1:d]@b)@(b-2*v))
  a[d:]=(x[d:]@b)@b
  return a*self.mult*self.w
 def optimize(self,w,mode='highs-ipm',**options):
  co=np.bincount(self.j,weights=w,minlength=len(self.names))
  z=linprog(-1e8*co,A_ub=self.le,b_ub=np.zeros(self.le.shape[0]),A_eq=self.eq,b_eq=np.zeros(self.eq.shape[0]),bounds=self.bounds,method=mode,options={'threads':1,'presolve':True,**options})
  self.sol=z
  if not z.success:raise ValueError(z.message)
  return -z.fun*1.e-8,z.x
 def moments(self,x):
  w=x[self.j]*self.mult*self.w
  return np.stack([w[p:q]@self.K[p:q].reshape(-1,121) for p,q in ((0,1),(1,self.d1),(self.d1,len(w)))]).reshape(3,11,11)
def run():
 v=np.ones(11);models=[Model(Cases(s,L)) for s,L in [(2,2),(8,4)]]
 for a in map(float,sys.argv[1:] or [.53]):
  total=0.;raw=np.zeros(3)
  for m in models:
   u,x=m.optimize(m.weights(v,a))
   A=m.moments(x)
   np.save('m_%.2f_%d.npy'%(a,m.C.base),x)
   print('max',m.C.base,a,u,'pieces',v@A@v,'sumw',[m.w[1:m.d1]@x[m.j[1:m.d1]],m.w[m.d1:]@x[m.j[m.d1:]]],flush=True)
   total+=u;raw+=v@A@v
  print('FINAL',a,total,'moments',raw,'best',raw[1]/(raw[1]+raw[2]),flush=True)
if __name__=='__main__':run()

