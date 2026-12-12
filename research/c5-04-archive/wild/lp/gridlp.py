from joint import *
from split import *
from functools import cache
import os
def coverage(mask):
 p=[tuple(sorted(((mask>>(side*4+j*2))&3).bit_count() for j in range(2)))for side in range(2)]
 return (*sorted(p),mask>>8&1)
@cache
def wt(u,v):
 a,b=u
 d=[10-sum(v),*v]
 return d[a]*(d[b]-(a==b))*(1 if a==b else 2)/90
def gridrows(cls,values,off,nv,clean=True):
 tags={m:(i,d)for m,i,d in read("gridpat")}
 cols=[row for row in read('gridcols')if not(clean and row[1])]
 rows=defaultdict(Counter)
 sel=defaultdict(Counter)
 for l,(m,s,*terms) in enumerate(cols):
  for u,v in zip(terms[::2],terms[1::2]):
   i,d=tags[u]
   rows[u][i]=-1
   rows[u][nv+l]=v/d
  sel[coverage(m)][nv+l]=-1
 assert len(rows)==len(tags)
 for (a,b,h),row in sel.items():
  for i,(u,v,t)in enumerate(values):
   if t!=h:continue
   w=wt(a,u)*wt(b,v)
   if a!=b:w+=wt(b,u)*wt(a,v)
   if w:row[off+i]=w
 print('grid',len(cols),len(rows),len(sel),flush=True)
 return [(r,0)for r in [*rows.values(),*sel.values()]],len(cols)
def setup(m,b,cap,grid=1):
 eq,ie,cls,deg=constraints(m,b,cap)
 off=N+len(cls)
 nv=off+len(deg)
 e,i=setup_joint(cls,nv);eq+=e;ie+=i;nv+=3
 added,values=splitrows(cls,nv);eq+=added;iv=nv;nv+=len(values)
 if grid:
  gr,n=gridrows(cls,values,iv,nv,grid>0)
  eq+=gr;nv+=n
 return eq,ie,cls,deg,nv
def test(m=68,b=96,cap=27,grid=1):
 import time
 eq,ie,cls,deg,nv=setup(m,b,cap,grid)
 Ae,be=mat(eq,nv);Ai,bi=mat(ie,nv)
 obj=np.zeros(nv);obj[N]=1.
 if grid>0:obj[34]=100
 print('matrix',Ae.shape,Ae.nnz,Ai.shape,Ai.nnz,time.process_time(),flush=True)
 o=so.linprog(obj,Ai,bi,Ae,be,options={'threads':1,'run_crossover':'off'},method='highs-ipm')
 print('done',m,b,o.status,o.fun,time.process_time(),flush=True)
 if o.status:return
 from moments import readmom
 print('moments',readmom(o.x),flush=True)
 print('primal',max(abs(Ae@o.x-be)),max(Ai@o.x-bi),'win',o.x[N],flush=True)
 np.save('grid%d_%d.npy'%(m,b),o.x)
if __name__=='__main__':test(*map(int,sys.argv[1:]))
