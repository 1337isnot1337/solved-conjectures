from sqfixed import *
from scipy.optimize import differential_evolution
def opt(case,thr,which):
 f=ForV(case,None)
 f.hp.changeRowBounds(f.nrows+3,-10,t)
 f.hp.addRow(-hp.kHighsInf,-thr,f.n,np.arange(f.n),-(f.R[which[0]].sum(axis=0)+f.R[which[1]].sum(axis=0)))
 def goal(z):
  v=np.r_[z,1-sum(z)]
  if min(v)<=0:return 5-min(v)
  r=f.go(v)
  if r<-.99:return 1.
  return -r
 r=differential_evolution(goal,[(.041,.6)]*3,popsize=10,maxiter=60,seed=312,atol=1e-6,x0=[.26,.24,.26],polish=False)
 v=np.r_[r.x,1-sum(r.x)]
 print(case,thr,which,round(-r.fun,6),v.round(5),flush=True)
 if -r.fun>0:
  a=f.go(v,1)[1];print(a.round(4),flush=True)
if __name__=='__main__':
 for t0 in [.945,1.,1.05]:
  for case,which in [(6,(0,2)),(7,(0,2)),(7,(0,3)),(7,(1,3))]:opt(case,t0,which)
