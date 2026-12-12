from sqm import *
from itertools import product
class ForV:
 def __init__(self,case=6,threshold=.95):
  s=SM(case,levels=5)
  f=self.f=s.f
  self.case=case
  self.n=f.n
  self.R=f.rs[:4]+t*f.one
  W=list(s.lines)
  if threshold is not None:W.append(self.R[0].sum(axis=0)+self.R[2].sum(axis=0)-threshold*f.one)
  self.nrows=len(W)
  self.hp=hpbuild(-np.array(W),np.zeros(len(W)),f.n)
  self.hp.changeColBounds(0,1,1)
  for k in S:self.hp.addRow(0.,0. if k<3 else t,0,[],[])
  self.score=f.rs[4]+t*f.one
 def go(self,v,ret=0):
  R=np.einsum('ijk,j->ik',self.R,v)
  R[:3]-=R[3]
  for i in S:
   for j in range(self.n):
    self.hp.changeCoeff(self.nrows+i,j,R[i,j])
  obj,sol,d=optimize(self.hp,-np.array(v)@self.score)
  if obj is None:return -100 if not ret else (-100,None)
  return -obj if not ret else (-obj,np.array(sol))
if __name__=='__main__':
 import sys
 m=int(sys.argv[1])
 V=np.array([(x,y,z,m-x-y-z) for x,y,z in product(range(1,m-1),repeat=3) if x+y+z<m],dtype=float)/m
 for case in [6,7]:
  for thr in [.96,1.04,1.2]:
   f=ForV(case,thr)
   ans=np.array([f.go(v) for v in V])
   i=np.argmax(ans)
   print(case,thr,'max',round(ans[i],5),'at',V[i].round(4),'fails',sum(ans>t),sum(ans>-1),flush=True)
   print(f.go(V[i],1)[1].round(4),flush=True)
