from a5 import graphs
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from pathlib import Path
import sys,warnings
warnings.filterwarnings('ignore',message='Unrecognized options')
def solve(i):
 g=graphs[i-1]
 f=Path("clauses%d"%i).read_text().splitlines()
 W=np.array(list(map(int,f[0].split())),dtype=int)
 deg=np.array([int(t).bit_count() for t in W])
 mx=max(deg)
 a=np.zeros((len(f)-1,len(W)))
 for row,line in enumerate(f[1:]):
  a[row,list(map(int,line.split()))]=1
 b=Bounds(0,1)
 best=-10000
 for lam in (500,60,50,40):
  r=milp(lam+20-3*deg,integrality=np.ones(len(W)),bounds=b,constraints=[LinearConstraint(a,1,np.inf)],options={'threads':1,'time_limit':40,'mip_rel_gap':0.0})
  if r.x is None:print('failed',i,r.message);continue
  ind=r.x>.5
  assert min(a@ind)>=1
  z=ind.sum()
  S=deg[ind].sum()
  val=3*g.number_of_edges()-20*z-z*z+3*S
  if val>best:
   best=val
   Path("witness%d"%i).write_text(' '.join(map(str,W[ind]))+'\n')
   print(i,r.success,z,S,val,dict(zip(*np.unique(deg[ind],return_counts=True))),flush=True)
  if z<=30 and abs(lam-2*z)<=1:break
for i in map(int,sys.argv[1:]):solve(i)
