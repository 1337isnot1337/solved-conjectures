from frame import *
import os,sys,numpy as np
def quart(md,mode=1):
 from split import X,Y
 import scipy.linalg as la
 here=os.getcwd()
 p=here.split('/hmark')[0]+'/lp'
 sys.path.append(p);os.chdir(p)
 import l as L
 import g as G
 import joint as J
 # orbit moments of up to four cuts, and full four-block mask types
 eq,ie,cls,deg=L.constraints(68,90)
 eq=eq[1+len(L.ex):-6]
 ie=ie[-sum(1 for a,b in ie if max([abs(v)for v in a.values()]+[0])<=1):] if False else [(a,b)for a,b in ie if max([abs(v)for v in a.values()]+[0])<=1]
 n=L.N+len(cls)
 eq1,ie1=J.setup_joint(cls,n)
 W=J.W
 x=[variable('quart',j)for j in range(n+3)]
 f=md.levels[12];m=f.moment
 x[0]=f.p;x[1]=f.avg(B);x[2]=f.avg((6,'B'))
 for i in range(3,11):
  a,b=L.P[i];s=(a&b).bit_count()
  x[i]=m((a.bit_count(),'B'),(b.bit_count(),'B'),s)
 md.ge(*x[L.N:])
 md.eq(x[L.N])
 scale=[.31**a*.115**b for a,b in zip(L.A,L.B)]
 for i in range(11,L.N):
  x[i]=x[i]*scale[i]
  md.ge(x[i])
 def row(r):
  assert not r[1]
  return sum((v*x[k]for k,v in r[0].items()),Form())
 for r in eq+eq1:md.eq(row(r))
 for r in ie+ie1:md.ge((-1)*row(r))
 # All arm moments averaged over a surviving split
 c=md.levels[9]
 sym={I:[(0,1)],X:[(1,1)],Y:[(2,1)],B:[(1,1),(2,1),(3,-1)]}
 def ar(i,j,l):
  if i==I and j==I:return c.p
  if i>j:return ar(j,i,l)
  if j==B:return c.moment(i,j,l)
  return variable('arm',9,i,j,l)
 def xy(i,j,l,fail=False):
  v=Form()
  for a,w in sym[i]:
   for b,z in sym[j]:
    m=2*a+8*b
    u=x[W[l][m|1]]
    v+=w*z*(u if fail else x[W[l][m]]-u)
  return v
 for i,j in combinations_with_replacement(sym,2):
  for k in range(min(i[0],j[0])+1):md.eq(ar(i,j,k)-xy(i,j,k))
 for r in range(4):
  keys=[i for i in sym if i[0]>=r]
  md.mat(9,r,'loss_xy',keys,lambda i,j:integrated(9,r,i,j,lambda u,v,s:xy(u,v,s,True)))
 if mode:
  from pathlib import Path
  import pickle
  fn=Path(here)/'smgram.pkl'
  if not fn.exists():
   th=[]
   for sh,n1,G1 in G.grams():
    A=(G1@np.asarray(scale)).reshape(n1,n1)
    v=1/np.sqrt(np.maximum(np.diag(A),max(1,A.max())*1e-12))
    vals,vec=la.eigh(v[:,None]*A*v)
    ks=vals>1.e-6
    if not ks.any():continue
    # Select linearly independent original rows to keep the blocks sparse
    V=(vec[:,ks]*np.sqrt(vals[ks])).T
    U,R,piv=la.qr(V,pivoting=True,mode='economic')
    sel=piv[:ks.sum()]
    loc=np.array([i*n1+j for i in sel for j in sel])
    H=G1.tocsr()[loc]
    th.append((sh,H,v[sel]))
   pickle.dump(th,fn.open('wb'))
  else:th=pickle.load(fn.open('rb'))
  for sh,H,v in th:
   if mode==1 and len(sh)>2 or mode==2 and len(sh)>3:continue
   M=[]
   for i in range(len(v)):
    r=[]
    for j in range(len(v)):
     h0=i*len(v)+j
     z=Form()
     for a in range(H.indptr[h0],H.indptr[h0+1]):
      p0,q=H.indices[a],H.data[a]
      t=x[p0]
      for key,val in t.items():z[key]=z.get(key,0.)+float(val)*q
     r.append(z)
    M.append(r)
   md.psd(('quart',sh),M,list(v*v))
 os.chdir(here)
 print('quart',len(eq),len(ie),len(cls),len(md.ps),flush=True)

