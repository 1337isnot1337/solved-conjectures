from esplit import *
from mixk import *
from rotate import rotate
import om0, on0
from seven import bands7
from flow import flow
import numpy as np
from scipy import sparse
import clarabel as cb
from math import sqrt

import sys,json,gzip
from time import process_time

class Program:
 def __init__(self):
  self.equal=[];self.upper=[];self.ps=[];self.cones=[]
 def eq(self,*args):
  self.equal.extend(args)
 def ge(self,*args):
  self.upper.extend(args)
 def mat(self,h,r,name,keys,fn):
  self.psd((h,r,name),table(keys,fn),[inverse_norm(h,i[0],r)for i in keys])
 def psd(self,name,mat,mult):
  s=list(map(sqrt,mult))
  assert len(s)==len(mat)
  self.cones.append((name,s,len(self.ps)))
  self.ps.extend((mat[j][i],s[i]*s[j]*(1 if i==j else sqrt(2)))for i in range(len(s))for j in range(i+1))
 def form(self,types):
  self.types=types
  self.fields={('delta',):len(types)}
  self.inv=[]
  n=len(types)
  ii=[];jj=[];co=[]
  def row(z,k,f):
   if k==('delta',) or k[0]=='variable':
    yield self.fields.setdefault(k,n+len(self.fields)),float(f)
   else:
    for j,v in enumerate(uncond(types,k)):
     if v:yield j,float(f)*v
  self.size=len(self.equal)+len(self.upper)+len(self.ps)
  for z,(a,b) in enumerate([(q,1)for q in self.equal+self.upper]+self.ps):
   for k,v in a.items():
    if v:
     for i,f in row(z,k,v):
      ii.append(z);jj.append(i);co.append(f*b)
  self.G=sparse.coo_matrix((co,(ii,jj)),shape=(self.size,n+len(self.fields))).tocsc()
  self.G.eliminate_zeros()
  self.index=sorted(self.fields,key=self.fields.get)
  return self
 def optimize(self,target,verb=0):
  m=self.G.shape[1];nn=len(self.types)
  c=np.zeros(m)
  for k,f in target.items():
   if k in self.fields:c[self.fields[k]]+=float(f)
   else:c[:nn]+=uncond(self.types,k)*float(f)
  unit=sparse.eye(nn,m,format='csc')
  Q=sparse.vstack([sparse.csc_matrix(unit.sum(axis=0)),-unit,-self.G],format='csc')
  b=np.r_[1.,np.zeros(len(self.types)+self.size)]
  cones=[cb.ZeroConeT(1),cb.NonnegativeConeT(nn),cb.ZeroConeT(len(self.equal)),cb.NonnegativeConeT(len(self.upper))]
  cones.extend(cb.PSDTriangleConeT(len(s))for _,s,_ in self.cones)
  cfg=cb.DefaultSettings();cfg.max_threads=1;cfg.verbose=bool(verb)
  cfg.tol_gap_abs=cfg.tol_feas=cfg.tol_gap_rel=5.e-9
  solver=cb.DefaultSolver(sparse.csc_matrix((m,m)),-c,Q,b,cones,cfg)
  z=solver.solve()
  self.z=np.array(z.z)[nn+1:]
  self.primal=np.array(z.x)
  result=c+self.G.T@self.z
  def show(v):
   return float(sum(float(f)*(self.primal[self.fields[k]]if k in self.fields else uncond(self.types,k)@self.primal[:nn])for k,f in v.items()))
  print('status',z.status,'obj',-z.obj_val,'time',process_time(),flush=True)
  print('res',np.max(abs(result[nn:])),np.sum(abs(result[nn:])),flush=True)
  self.show=show
  print('mix',[(self.types[i],round(v,5))for i,v in enumerate(self.primal[:nn])if v>.001], 'rho',show(rho),'delta',show(delta),flush=True)
  print('duals',np.round([min(result[:nn]),max(result[:nn])],7),flush=True)
  print('bands7',np.round([sum(self.primal[m]for k,m in self.fields.items()if k[1:3]==('7state',i))for i in range(8)],6),flush=True)
  for h,v in self.states.items(): print('states',h,np.round([show(t)for t in v],4),flush=True)
  for h,f in self.levels.items():
   if h%3==0:
    print('odd',h,round(show(f.p),6),round(show(f.avg(B))/show(f.p),5));continue
   P=show(f.p)
   print('h',h,round(P,6), 'single',np.round([show(f.avg(T))/P,show(f.avg(S))/P,show(f.moment(T,T,1))/P],4), 'B', np.round([show(f.avg(U))/P,show(f.avg(B))/P,show(f.moment(U,U,3))/P],4) if h>=7 else '',flush=True)
   if h==7:
    for i in (S,T,B,U):
     print(i,'pass',np.round([float(inverse_norm(h,i[0],r))*show(integrated(h,r,i,i,f.moment))for r in range(i[0]+1)],7),flush=True)
     if i[1]!='B':print(' raw',np.round([float(inverse_norm(h,i[0],r))*show(integrated(h,r,i,i,f.raw))for r in range(i[0]+1)],7),flush=True)
  return z,self.z

def build(m,cap,marks,arms):
 child=None
 m.levels={}
 m.ge(*hist)
 for h in range(4,N,3):
  parent=Frame(m,h,cap,marks)
  m.levels[h]=parent
  if child:split(parent,child,arms)
  if h==7:bands7(parent)
  child=parent
 cost=om0.build(m,on0.lower_bounds('../n33/covers'),0,F(2,3),cap,marks,arms,N==34)
 for h in range(7,N-3,3):
  rotate(m.levels[h],m.levels[h-1])
 m.states=flow(m,int(sys.argv[5]))
 return m.levels[4].p

def run(args,tps=None):
 cap,marks,arms=map(int,args[:3])
 md=Program()
 cost=build(md,cap,marks,arms)
 print('build',len(md.equal),len(md.upper),len(md.ps),len(md.cones),process_time(),flush=True)
 if tps is None:
  tps=tuple(types(N//2))
  if int(args[3]):tps=tuple(dict.fromkeys(tps[:4]+tps[-4:]))
 md.form(tps)
 print('generated',md.G.shape,md.G.nnz,process_time(),flush=True)
 status,z=md.optimize(cost,len(args)>5)
 return md,status,z
if __name__=='__main__':
 run(sys.argv[1:])

