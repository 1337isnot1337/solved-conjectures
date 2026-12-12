from model import *
from nines import lower_bounds
import model,nines
model.bands=nines.bands
import numpy as np
from scipy import sparse
import clarabel as cb
from math import sqrt
import mKernel as mk
import sys,json,gzip
from time import process_time

@cache
def uncond(types,k):
 if k[0]=='one':return np.ones(len(types))
 if k[0]=='rho':return np.array([int(p[0]==2)for p in types])
 if k[0]=='mean':
  _,h,i=k;t=(33-h)//3
  y=sum(float(w)*33*comb(t,j)*comb(16,(i[0]+3*j)//2)/comb(33,i[0]+3*j) for j,w in terms(t,i))
  return np.full(len(types),y)
 _,h,i,j,l=k;assert k[0]=='raw'
 t=(33-h)//3
 M=mk.atom(33,h,types,i[0],j[0],l)
 return sum(float(a*b)*M[:,u,v] for u,a in terms(t,i)for v,b in terms(t,j))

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
  print('mix',self.primal[:nn], 'rho',show(rho),'delta',show(delta),'p9',show(variable(9,I)),flush=True)
  print('values',result[:nn],flush=True)
  print('raw1',sum(4*float(c)*(uncond(self.types,('raw',9,U,U,l))@self.primal[:nn])for l,c in enumerate(forward(9,3,3)[1])),flush=True)
  for h,f in self.levels.items():
   P=show(f.p);u=show(f.avg(U));b=show(f.avg(B))
   print('h',h,np.round([P,u/P,b/P,show(f.avg(E))/P,show(f.moment(U,U,3))/P],4),flush=True)
   if h==9:
    for i in (B,U,E,M):
     print(i,'pass',np.round([float(inverse_norm(h,3,r))*show(integrated(h,r,i,i,f.moment))for r in range(4)],7),flush=True)
     if i!=B:print(' raw',np.round([float(inverse_norm(h,3,r))*show(integrated(h,r,i,i,f.raw))for r in range(4)],7),flush=True)
    print('bp',[(k,round(show(variable("count",k)),6))for k in range(28,85)if show(variable("count",k))>1e-4])
  for k in range(1,int(sys.argv[9])+1):
   masses=[(a[2],self.primal[i])for a,i in self.fields.items()if len(a)>2 and a[1]=='exact' and len(a[2])==2**k]
   print('cut mass',k,sum(x for a,x in masses),[(a,round(float(x),4))for a,x in masses if x>0.003],flush=True)
  print("pr",show(variable("parity")))
  g=show(variable('parity'))
  from flag2 import parts,shape,ways,tr,sub
  sizes=shape['G']
  def places(a,b):return np.round(a/b,5)
  print("place",[(key[2],key[3],places(self.primal[i],g))for key,i in self.fields.items()if key[0:2]==('variable','place')])
  for t in parts(sizes,3):
   u=[]
   for s in parts(sub(sizes,t),4):
    C=tr((t,s,sub(sub(sizes,t),s)))
    val=show(variable('GG',min(C,tr(C))))*220/ways(sizes,t)/g
    if val>1e-4:u.append((s,round(val,4)))
   print("gg",t,round(sum(z for x,z in u),3),sorted(u,key=lambda t:-t[1])[:4])
  inspect(self,show)
  return z,self.z
def inspect(md,show):
 f=md.levels[9];g=md.levels[12];h6=md.levels[6]
 def see(f,items):
  pp=show(f.p)
  for i,j in items:
   print(f.h,i,j,"mean",round(show(f.avg(i))/pp,5),round(show(f.avg(j))/pp,5),"products",np.round([show(f.moment(i,j,l))/pp for l in range(min(i[0],j[0])+1)],6))
 see(g,[(B,B),(B,(6,'B')),((6,'B'),(6,'B')),(U,U),(U,(6,'U'))])
 see(f,[(B,B),(B,E),(B,U),(B,M),(M,M)])
 see(h6,[(U,U),(M,M),(U,E),(M,E)])
 p=g.p;m=g.moment
 print('x,y,xy conditional in h9',*[round(show(t)/show(f.p),6)for t in [g.avg(B)-m(B,B,0),g.avg((6,'B'))-m(B,(6,'B'),3),g.avg(B)-m(B,B,0)+g.avg((6,'B'))-m(B,(6,'B'),3)-f.avg(B)]])
 print('arms x,y,xy check',[(k,round(md.primal[i]/show(f.p),4))for k,i in md.fields.items() if len(k)>4 and k[1:3]==('arm',9) and k[3][1] in ('X','Y') and k[4][1] in ('X','Y')])
 print('alpha2/alpha3',round(show(9*f.avg(B)-3*f.p-6*f.moment(B,B,0))/show(f.p),6),round(show(f.p-3*f.avg(B)+3*f.moment(B,B,0))/show(f.p),6))
 print('uncond u,uu vs pass')
 for t in md.levels.values():
  print(t.h,*np.round([show(t.raw(I,U,0)),show(t.avg(U)),show(t.raw(U,U,3)),show(t.moment(U,U,3))],5))
def run(args,typ=None):
 lo,hi,r,d=map(F,args[:4])
 cap,marks,arms,detail=map(int,args[4:8])
 md=Program()
 md.levels={}
 cost=build(md,lower_bounds("covers"),lo,hi,cap,marks,arms,detail,(28,34,40,41,43,47,85))
 md.ge(F(sys.argv[10])*md.levels[9].p-variable("parity"))

 from flag2 import joint
 joint(md)
 from quart import quart
 quart(md,int(sys.argv[11]))
 from gap import exact
 exact(md,2)
 from whole import full
 full(md,int(sys.argv[9]))
 from attachport import buildport
 buildport(md,int(sys.argv[12]))
 print('build',len(md.equal),len(md.upper),len(md.ps),len(md.cones),process_time(),flush=True)
 if typ is None:typ=((3,)+(2,)*7,(2,)*7+(3,),(5,)+(2,)*6,(17,),(2,15),(3,14),(4,)+(2,)*5+(3,))
 md.form(typ)
 print('generated',md.G.shape,md.G.nnz,process_time(),flush=True)
 status,z=md.optimize(r*rho+d*delta-cost,len(args)>11)
 return md,status,z
if __name__=='__main__':
 run(sys.argv[1:])

