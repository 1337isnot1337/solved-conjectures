from shapes5 import *
from scipy import sparse as sp
import highspy as hs
from math import comb
import time
cdata=np.load('color.npz')
Z,hit,mult,pmap,qmap,d=(cdata[k]for k in ['Z','hit','mult','p','q','d'])
n=len(hit)
bad=(hit[:,None]>>np.arange(15))&1
graphs=np.array([m for _,m in grph(4)])
def bcode(z,ix):
 return ((np.asarray(z)[...,None]>>np.arange(15)&1)[...,ix])@(1<<np.arange(np.shape(ix)[-1]))
def classes(only):
 path=Path('classes%d.npz'%only)
 if path.exists():
  out=np.load(path);return tuple(out[k]for k in ('group','tau','aut'))
 G=[];T=[];Q=[]
 ih=np.arange(len(hit))
 for i,z in enumerate(graphs):
  stabil=bcode(z,qmap)==z
  sel=pmap[stabil].min(axis=0)==ih
  sel &= hit&z==hit
  if only:sel&=hit>0
  idx=ih[sel]
  G.extend([i]*len(idx));T.extend(idx)
  Q.extend(np.sum(pmap[stabil][:,idx]==idx,axis=0))
 g,t,w=map(np.array,(G,T,Q))
 np.savez(path,group=g,tau=t,aut=w)
 return g,t,w
cycles=[i for i,z in enumerate(prof.cycles)if z[0]!=4 and 6 not in z[1:]]
def aggregate():
 path=Path('cmat2.npy')
 if path.exists():return np.load(path)
 K=np.memmap('pairs.bin','i4',mode='r').reshape(-1,n,n)
 out=np.zeros((len(K),n,15))
 for i,q in enumerate(K):
  X=(q+q.T)@bad
  out[i]=sum(X[a][:,np.argsort(b)] for a,b in zip(pmap,qmap))*105/(1401400*120)+bad*(15*mult[:,None]/2027025)
 np.save(path,out)
 return out
def mapblocks(num):
 ix=[i for i,e in enumerate(ed) if max(e)<num]
 sel=list(range(num))+[5+i for i in ix]+([14]if num==3 else [])
 tri=[(a,b)for a in range(6)for b in range(a,6)]
 idx=[i for i,(a,b)in enumerate(tri) if b<=num]
 tr=(Z[:,idx]@(1<<np.arange(0,len(idx)*2,2))).astype(int)
 _,tag=np.unique(tr,return_inverse=True)
 Q0=np.where(np.all(qmap[:,:num]<num,axis=1))[0]
 R=np.array([np.flatnonzero(np.all(qmap[:,:num]==np.array(z),axis=1))[0]for z in combinations(range(5),num)])
 return sel,tag,Q0,R
if __name__=='__main__':
 W=aggregate()
 print(W.shape,W.sum(axis=1)[0].round(3),flush=True)
 for k in (2,3):
  ix,t,q,r=mapblocks(k)
  print(k,len(ix),len(set(t)),len(q),len(r))
 for mode in (1,0):
  g,t,w=classes(mode);print('mode',mode,len(g),'seconds',time.process_time(),flush=True)

