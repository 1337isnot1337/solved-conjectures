from sqa import *
from itertools import permutations
class VX:
 def __init__(self,case,high=False,need=None):
  f=Group(case)
  self.f=f
  self.case=case
  self.n=n=len(f.E)+1
  i,j=f.pair
  L=list(f.L[:(-3 if j!=None and case>0 else -2)] if j!=None else f.L)
  self.R=R=f.rs+t*f.one
  # S and only one external type per list, repeated endpoints up to four positions
  for z in range(4,len(R)):
   for k,l in B:
    if not (np.any(f.v(k,z)) and np.any(f.v(l,z))):continue
    u=v=2;L.append(f.one+f.h[k]+f.h[l]-4*f.v(k,l)-2*f.v(z,k)-2*f.v(z,l))
    for k1,l1 in [(k,l),(l,k)]:
     L.append(f.one+3*f.h[k1]-3*f.v(k1,l1)-3*f.v(z,k1)-f.v(z,l1))
  if high:L.append(f.v(i,j)-float(high)*f.one)
  if need is not None:
   a,b,w=need
   L.append(R[a].sum(axis=0)+R[b].sum(axis=0)-w*f.one)
  self.L=np.vstack([f.one,L])[:,:n]
  self.R=self.R[:,:,:n]
  self.opt=hpbuild(-self.L,np.zeros(len(self.L)),n)
  self.opt.changeColBounds(0,1,1)
  self.r=self.opt.getNumRow()
  for k in S:self.opt.addRow(-hp.kHighsInf if k==3 else 0.,t if k==3 else 0.,0,[],[])
 def solve(self,v,ex=1,b=0,coeff=None):
  Y=np.einsum('ijk,j->ik',self.R,v)
  for k in S:
   u=Y[k]-Y[3] if k<3 else Y[3]
   for j,d in enumerate(u):self.opt.changeCoeff(self.r+k,j,d)
  v= ((Y[4]+ex*Y[5]) if len(Y)>5 else Y[4])+b*Y[3] if coeff is None else coeff@Y
  obj,sol,d=optimize(self.opt,-v)
  if obj is None:return None,None
  return -obj,np.array(sol)
 def test(self,v,ratio,threshold=0):
  obj,sol=self.solve(v,b=ratio)
  if sol is None:return -1
  return obj-(len(self.R)-4+ratio)*t
def scan(cond):
 case,high,need,pow=cond
 f=VX(case,high,need)
 from scipy.optimize import differential_evolution
 def goal(v1):
  v=np.r_[v1,1.-sum(v1)]
  if min(v)<.03:return 10.
  return -f.test(v,pow)
 z=differential_evolution(goal,[(.03,.67)]*3,atol=1e-5,popsize=8,maxiter=60,x0=[.25,.25,.25],seed=409,polish=False)
 v=np.r_[z.x,1-z.x.sum()]
 _,sol=f.solve(v,b=pow)
 if sol is not None:
  print(cond,'gap',round(-z.fun,5),'v',v.round(5),'s',round(v@f.R[3]@sol,5),'Y',sol.round(4),flush=True)
 else:print(cond,'empty',flush=True)
if __name__=='__main__':
 for case,h,r in [(6,None,.5),(7,None,.9),(3,.527,-.42),(4,.527,-.42),(1,.527,.4)]:
  scan((case,h,None,r))
  for i,j in [(0,2),(0,3),(1,3)][:3 if case in [3,7] else 1]:
   scan((case,h,(i,j,.93),r))
