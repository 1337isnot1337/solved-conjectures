from setup import *
from itertools import permutations
ed=list(combinations(range(5),2))
def row(z,u,v):
 a=lambda i:(z>>i)&1
 b=lambda i,j:(z>>(5+ed.index(tuple(sorted((i,j))))))&1
 data=[]
 for w in set(range(5))-{u,v}:
  s,t=sorted(set(range(5))-{u,v,w})
  data.append(a(w)+2*b(u,w)+4*b(v,w)+8*b(s,t))
 return (a(u),a(v),b(u,v)),sorted(data)
def clsdata(lt=4):
 from pathlib import Path
 if not Path('zdata.npy').exists():
  cls=grph(lt)
  p=np.array([[(*code,*v)for i,j in permutations(range(5),2)for code,v in [row(mask,i,j)]]for _,mask in cls],dtype=np.uint8)
  np.save('zdata.npy',p)
 return np.load('zdata.npy')
def report(v):
 P=clsdata().reshape(-1,6)
 mu=np.repeat(v/20,20)
 for c in [(0,0,0),(0,0,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)]:
  idx=(P[:,:3]==c).all(axis=1)
  y=mu[idx];pr=y.sum()
  if pr<=1.e-8:continue
  t=P[idx,3:]
  y=y/pr
  up=np.eye(16)[t].sum(axis=1)
  dist=y@up/3
  fail=t.astype(bool).sum(axis=1)
  counts=np.bincount(fail,y,minlength=4)
  W=(up.T*y)@up/6-np.diag(dist)/2
  # fundamental level1..3 mixture Kneser(9,3)
  d=np.diag(dist)-np.outer(dist,dist)
  A=W-np.outer(dist,dist)
  print(c,round(pr,5),'n0,1,2,3',counts.round(4),'density',round(dist[0],4),'eig',np.linalg.eigvalsh(A+d/2)[:3].round(5))
  print('nf',np.round(84*dist,3))
if __name__=='__main__':report(np.load('shift0.035.npy')[N:])
