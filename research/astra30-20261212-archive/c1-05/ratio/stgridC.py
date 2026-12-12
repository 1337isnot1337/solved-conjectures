from strob import *
from stgain import gain
glist[5]=.64
variants={(1,7):np.array([.5135,.531]),(3,13):np.array([gain(u,.51627) for u in [.5135,.531]])}
class Solve(Trial):
 def __init__(self):
  super().__init__(slopes([0,.43,.58,.71,.80,.89,.95,.98,1.]))
  if LIMITED: 
   for f in self.fam:
    row=f.A[f.key+3]+1.5*f.A[f.key+1]
    f.h.addRow(-hp.kHighsInf,2.25,len(row),np.arange(len(row)),row)
  self.cache=[]
  self.scuts=[]
  self.n=0
  self.fixed=[(f,m) for f in self.fam for m in ['high','low','one','two'] if m!='two' or f.i==1 and f.j==15 if m!='one' or (f.i,f.j) in [(1,15),(3,5),(7,11)] if m!='low' or (f.i,f.j)!=(1,15)]
 def oracle(self,w,full=False):
  new=[]
  for f,m in self.fixed:
   if m=='two':
    par=[(0.,1.)]
    mode='one'
    pass
   else:par=[(1.,0.)] if m=='one' else self.s;mode=m
   theta=w[2]+w[3]
   gs=variants.get((f.i,f.j),np.array([f.g,f.g]))
   ep=f.E.index((f.i,f.j))
   if (f.i,f.j) in variants and theta>1e-9:
    f.g=gs@w[2:]/theta
    f.h.changeCoeff(f.key+5,ep,f.g-1)
    f.h.changeCoeff(f.key+6,ep,2*f.g-1)
    f.h.changeRowBounds(f.key+6,-hp.kHighsInf,f.g*c0)
   if theta<=1e-9 and m not in ['one','two']:continue
   mat=np.array(par)
   rhs=mat.sum(axis=1)
   vec=(mat@(f.w@np.zeros(len(f.E)+1))).T if False else None
   O=(mat@(w[:2]@f.w))+(theta*f.sc if m=='high' else 0.)
   bound=-(w@np.array([t,4*t,t,t]))*rhs+((1-f.g)/2*theta if m=='low' else 0.)
   mx=-1e6;win=None
   for u,r,ab in zip(O,bound,par):
    v,opt,d=optimize(f.h,-u)
    if v is None:
     f.h.clearSolver();v,opt,d=optimize(f.h,-u)
     if v is None:continue
    if r-v>mx:
     mx=r-v;win=opt,ab
     if not full and mx>1e-4:break
   if mx>-3e-7 or full and win is not None:
    opt,ab=win
    V=np.array(ab)@np.array([k@opt for k in f.w])
    p=opt[ep]
    score=p-gs*max(p,2*p-c0) if m=='high' else ((1-gs)/2 if m=='low' else np.zeros(2))
    vec=np.r_[V,score]-sum(ab)*np.array([t,4*t,t,t])
    new.append((mx,vec,f,m,ab,-f.A[f.key]@opt,-f.A[f.key+2]@opt))
   if m=='two':pass
  return sorted(new,key=lambda x:-x[0])
 def box(self,box,init,verbose=False):
  self.update([q/1000 for q in box])
  h=hpbuild([-np.eye(5)[k] for k in range(4)]+[np.array([1.,4.,1.,1.,0.]),np.array([-1.,-4.,-1.,-1.,0.]),np.array([0.,0.,0.,0.,1.])],[0.,0.,0.,0.,1.,-1.,1.],5)
  w=init
  cuts=[]
  for step in range(40):
   new=self.oracle(w)
   if not new:return True,w,[],0,step
   if verbose:print('cut',w,[(k[2].i,k[2].j,k[3],round(k[0],6),k[5],k[6]) for k in new[:3]],flush=True)
   for item in new:
    h.addRow(-hp.kHighsInf,0,5,np.arange(5),np.r_[item[1],1.])
   cuts.extend(new)
   obj,sol,d=optimize(h,np.array([0.,0.,0.,0.,-1.]))
   if sol is None:raise Exception('No sol')
   if obj>-3.5e-7:
    use=[(item,-y) for item,y in zip(cuts,d[7:]) if -y>1e-7]
    return False,np.array(sol[:4]),use,obj,step
   w=np.array(sol[:4])
  raise ValueError(box)
 def process(self,box,init=np.array([.04,.014,.75,.154]),depth=0):
  self.n+=1
  hl,hh,pl,ph=box
  if 2000+2*hh<pl or 3*pl>4000+12*hh:print('EMPTY',box,flush=True);return
  
  yes,w,use,obj,k=self.box(box,init)
  if yes:print('PASS',box,[int(round(j*10**9)) for j in w],k,flush=True);return
  if depth>=24 or hl+2>=hh and pl+2>=ph:
   print('FAIL',box,w,obj,[(round(x[5],4),round(x[6],4),x[2].i,x[2].j,x[3],round(y,2)) for x,y in use],flush=True)
   return
  coords=np.array([x[5:7] for x,y in use])*1000
  delta=coords.max(axis=0)-coords.min(axis=0)
  if hl<1100 and hh>900 and pl<3920 and ph>3920 and min(hh,1100)>=max(hl,900) and ph-pl<=500:
   idx,m=1,3920
  elif pl>=3920 and hl<1100 and hh>1100:idx,m=0,1100
  elif pl>=3920 and hl<900 and hh>900:idx,m=0,900
  else:
   idx=0 if 3*delta[0]>=delta[1] else 1
   if box[2*idx+1]-box[2*idx]<=1:idx=1-idx
   lo,hi=box[2*idx:2*idx+2]
   cor=coords[:,idx];m=int(round((max(cor)+min(cor))*.5))
   if hi-lo>300:m=50*round(m/50)
   elif hi-lo>50:m=10*round(m/10)
   m=max(lo+max(1,(hi-lo)//8),min(hi-max(1,(hi-lo)//8),m))
  print('split',box,idx,m,round(obj,7),k,flush=True)
  b1=list(box);b1[2*idx+1]=m
  b2=list(box);b2[2*idx]=m
  self.process(tuple(b1),w,depth+1)
  self.process(tuple(b2),w,depth+1)
if __name__=='__main__':
 for LIMITED in [True,False]:
  s=Solve()
  for b in ([(0,1100,2108,3750)] if LIMITED else [(1100,1600,2108,4000),(1600,10000,2108,4000)]):s.process(b)
