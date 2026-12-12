from plainfast import *
from pathlib import Path
import pickle
def get(kind):
 f=Path('plcache8-'+kind)
 if not f.exists():
  note('create',kind)
  q=list(gen(kind))
  note('made',kind,len(q))
  with open(str(f)+'.tmp','wb') as a:pickle.dump(q,a,protocol=5)
  os.replace(str(f)+'.tmp',f)
  return q
 with open(f,'rb') as a:return pickle.load(a)
def gen(kind):
 if kind=='core':
  yield from psd(.16,.32,.08,.29,True)
 elif kind=='cuts':
  yield from cb()
 elif kind=='local':
  for r in (6,7):
   v=E(0,7) if r==7 else E(6,7)
   yield tuple(locally(r,[1,v],r==7))
 elif kind=='p' or kind=='deg':
  for r in ((0,2,4) if kind=='p' else (1,3,5)):
   for key,sel in rooted(r):
    def make(g):
     yield 1
     if kind=='p':yield E(6,7,g)
     else:
      for i in range(r):yield E(i,7,g)
    g=gram(r,(N-1-r)//2,sel,make)
    n,u,a=next(g)
    yield r,key,n,u,a,[z[2] for z in g]
 elif kind=='link':
  yield link(6)
 else:raise ValueError(kind)
if __name__=='__main__':
 import sys
 for k in sys.argv[1:]:
  a=get(k)
  note(k,len(a))
  if k=='core':note('core entries',sum(A.nnz for _,n,u,A in a),max(n for _,n,u,A in a))
  if k=='local':note('l',[(a.shape,b.nnz) for a,b in a])
  del a
