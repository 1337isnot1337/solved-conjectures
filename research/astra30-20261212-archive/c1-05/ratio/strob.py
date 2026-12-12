import numpy as np, highspy as hp
from itertools import combinations, combinations_with_replacement as cwr
from collections import Counter
t=1/7; g0=.51627; c0=.5858
L=[1,2,4,8];C=15
pairs=[(1,15),(1,3),(1,7),(3,5),(3,13),(3,7),(7,11),(3,15),(7,15)]
glist=[.5,g0,g0,.5,g0,.7,.64,g0,.77]
def slopes(vals=[0,.4,.55,.7,.8,.88,.94,.98,1.]):
 res=[]
 for l,r in zip(vals,vals[1:]):
  x=.5+1/(l+r); y=.5+l*r/(l+r)
  res+=[(x,y),(y,x)]
 return sorted(res)
def hpbuild(A,b,m=1):
 h=hp.Highs()
 for k,v in dict(threads=1,output_flag=False,solver='simplex',presolve='off',primal_feasibility_tolerance=1e-8,dual_feasibility_tolerance=1e-8).items():h.setOptionValue(k,v)
 h.addVars(m,np.full(m,-hp.kHighsInf),np.full(m,hp.kHighsInf))
 for a,d in zip(A,b):
  nz=np.flatnonzero(a)
  h.addRow(-hp.kHighsInf,d,len(nz),nz,a[nz])
 return h
def optimize(h,w):
 h.changeColsCost(len(w),np.arange(len(w),dtype=np.int32),w)
 h.run()
 if h.getModelStatus()!=hp.HighsModelStatus.kOptimal:
  return None,None,None
 sol=h.getSolution()
 return h.getObjectiveValue(),sol.col_value,sol.row_dual
class Family:
 def __init__(self,i,j,g,extra=None,M=5):
  self.i,self.j,self.g=i,j,g
  V=sorted(set(L+[C,i,j]))
  E=[x for x in cwr(V,2) if x[0]&x[1]]
  self.E=E
  eye=np.eye(len(E)+1)
  blank=np.zeros(len(E)+1)
  def var(u,v):
   return eye[E.index(tuple(sorted((u,v))))] if u&v else blank
  def profile(x):return sum(var(u,v) for u,v in combinations(x,2))
  A=[];b=[]
  def add(line,bd):A.append(line);b.append(bd)
  for k in V:add(var(k,k),0)
  for l in range(2,M+1):
   for x in cwr(V,l):
    if x[0]!=x[-1] and all(k&r for k,r in combinations(x,2)) and (l<=4 or set(x)<=set(L+[C])):add(profile(x),1)
  star=np.array([var(k,C) for k in L])
  for v in star:add(-v,-.527)
  self.key=len(A)
  for v in [-var(C,C), sum(star)]:
   add(-v,0);add(v,10.)
  if extra:extra(add,var)
  y=var(i,j)
  add(-y,0)
  add(eye[-1]-(1-g)*y,0)
  add(eye[-1]-(1-2*g)*y,g*c0)
  self.A=np.array(A);self.b=np.array(b)
  self.h=hpbuild(A,b,len(E)+1)
  self.w=np.array([[var(k,C),sum(var(k,u) for u in L)] for k in (i,j)])
  self.t=np.array([t,4*t])
  self.sc=eye[-1]
 def update(self,hl,hh,pl,ph):
  for k,d in enumerate([-hl,hh,-pl,ph]):self.h.changeRowBounds(self.key+k,-hp.kHighsInf,d)
  self.b[self.key:self.key+4]=[-hl,hh,-pl,ph]
 def test(self,params,ab,mode,sol=False):
  x,y=ab
  obj=x*self.w[0]+y*self.w[1]
  if mode=='one':obj=self.w[0]
  v=(params[:2]@obj)
  if mode=='high':v=v+params[2]*self.sc
  obj_val,opt,dual=optimize(self.h,-v)
  if opt is None:return None,None
  vec=obj@opt-(1 if mode=='one' else x+y)*self.t
  ct=(opt[-1] if mode=='high' else 0 if mode=='one' else (1-self.g)/2)-(1 if mode=='one' else x+y)*t
  z=np.r_[vec,ct]
  return z@params,(z,dual,opt) if sol else z
class Trial:
 def __init__(self,s=slopes()):
  self.fam=[Family(i,j,g) for (i,j),g in zip(pairs,glist)]
  self.s=s
 def update(self,box):
  for f in self.fam:f.update(*box)
 def find(self,w,allc=False):
  out=[]
  for f in self.fam:
   for mode in ['high','low','one']:
    if mode=='one' and (f.i,f.j) not in [(1,15),(3,5),(7,11)]:continue
    if mode=='low' and (f.i,f.j)==(1,15):continue
    if w[2]<1e-8 and mode!='one':continue
    a0=(-10,None,None)
    for ab in self.s if mode!='one' else [(1.,0.)]:
     v,z=f.test(w,ab,mode)
     if v is None:continue
     if v>a0[0]:a0=v,z,ab
    if a0[0]>1e-8 or allc:
     out.append((*a0,(f.i,f.j),mode))
  return sorted(out,key=lambda m:-m[0])
 def run(self,box,verbose=False,init=None):
  self.update(box)
  h=hpbuild([-np.eye(4)[k] for k in range(3)]+[np.array([1.,4.,1.,0.]),np.array([-1.,-4.,-1.,0.]),np.array([0.,0.,0.,1.])],[0.,0.,0.,1.,-1.,1.],4)
  w=np.array([.06,.02,1.])/1.14 if init is None else init
  for step in range(30):
   cut=self.find(w)
   if verbose:print('step',step,np.round(w,6),[(c[3],c[4],round(c[0],6),np.round(c[2],3)) for c in cut[:3]],flush=True)
   if not cut:return True,w
   for v,z,ab,k,m in cut:
    h.addRow(-hp.kHighsInf,0,4,np.arange(4),np.r_[z,1.])
   obj,sol,d=optimize(h,np.array([0.,0.,0.,-1.]))
   if sol is None:return False,None
   if obj>1e-8:
    if verbose: print('failed',np.round(sol,7))
    return False,np.array(sol)
   w=np.array(sol[:3])
  return False,None
if __name__=='__main__':
 trial=Trial()
 for box in [(.19,20,2.108,4),(.19,1.,2.108,4),(1.,10.,2.108,4),(1.,1.,2.108,4),(.6,.6,2.4,2.4),(.95,.95,3.7,3.7),(.75,.75,2.95,2.95),(1.5,10.,2.108,4),(.19,1.5,2.108,2.4)]:
  print('box',box,flush=True)
  print(trial.run(box,True),flush=True)
