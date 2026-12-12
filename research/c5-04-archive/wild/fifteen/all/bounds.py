from rd1 import *
from ctest import V
import os,sys
from pathlib import Path
import scipy.spatial as spatial
from functools import cache
cwd=os.getcwd()
sys.path.insert(0,os.path.abspath('../../wedge'))
os.chdir('../../wedge')
import prof
os.chdir(cwd)
@cache
def typespec():
 order=prof.types
 inv={tuple(k):i for i,k in enumerate(V[:,1:6])}
 W=V[[inv[a,b,c,e,d]for a,b,c,d,e in order]]
 # columns 6:9 have counts c, 9:13 row totals
 z=np.load('../../wedge/pr.npz')
 P=z['P'].astype(int)
 good=np.array(list(prof.good))
 z0=P[:,prof.ids]
 j=z0[:,1:3].sum(axis=1)
 h=z0[:,4:].sum(axis=1)
 omit=(P[:,prof.bad].sum(axis=1)==0)&((h+3*j<4)|np.isin(z0@np.power(5,np.arange(8)),good)|((h==2)&(j==1))|((h==0)&(j==2)))
 K=z['K']
 return P,W,K,omit

def allprofiles():
 P,W,K,omit=typespec()
 M=P@W
 print(M[0],len(M),omit.sum())
 assert np.all(M[:,:6]==np.array([15,3,3,3,3,9]))
 for c in allc:
  if c[0]<c[1]:continue
  H=M[(M[:,6:9]==c).all(axis=1)&~omit,9:]
  hh=np.unique(H,axis=0)
  print(c,len(H),len(hh),hh.min(axis=0),hh.max(axis=0),hh.sum(axis=1).min(),hh.sum(axis=1).max(),flush=True)
  CH=spatial.ConvexHull(hh)
  print('hull',len(CH.vertices),len(np.unique(CH.equations.round(8),axis=0)))
if __name__=='__main__':allprofiles()
