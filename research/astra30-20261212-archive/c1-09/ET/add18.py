from findmore import *
from size18 import adapt
import numpy as np,json,time
from math import factorial
M=np.memmap('cardmap.dat',mode='r',dtype=np.int32,shape=(6222,7776))
D=np.load('lookup.npy',mmap_mode='r')
n=18;start=time.time()
def contents(G):
 V=np.array(list(combinations_with_replacement(range(n),5)),dtype=np.int32)
 Y=np.array(G);P=np.stack([Y[V[:,i],V[:,j]]for j in range(5)for i in range(j)])
 h=D[(6**np.arange(9,-1,-1))@P];assert h.min()>=0
 return np.unique(h)
def instances(G):
 # collapse one or more pairs of twins whose internal edge specifies the diagonal
 t=twin(G)
 for k in range(len(t),-1,-1):
  for C in combinations(t,k):
   if len({x for c in C for x in c})!=2*k:continue
   V=[x for x in range(6) if x not in [b for a,b in C]]
   R=[[G[a][b]for b in V]for a in V]
   for a,b in C:R[V.index(a)][V.index(a)]=G[a][b]
   yield R
def reserve(solver,h,G):
 return [h(i,j,G[i][j])for j in range(len(G))for i in range(j+1)if G[i][j]>=0]
if __name__=='__main__':
 label=sys.argv[1];a=np.fromfile(label+'.scores')
 R=np.fromfile('support.dat',dtype=np.int32).reshape(-1,565359).sum(axis=0)
 score=a*(R==0)
 ix=np.argsort(score)[:60].tolist()
 so={};found={};maps=[];supp=set(np.flatnonzero(np.load('plus.npy')))
 build=adapt()
 for i in ix:
  gen=list(instances(graph6(int(i))))
  res=[]
  for G in gen:
   h=len(G)
   if h not in so:so[h]=build(n,3,h)
   S,f=so[h];S.conf_budget(6000)
   a=S.solve_limited(assumptions=reserve(S,f,G));res.append(a)
   if a:
    T=set(S.get_model());Y=[[next(c for c in range(6)if f(k,j,c)in T) for j in range(n)] for k in range(n)]
    assert all(Counter(y)==dict.fromkeys(range(6),3)for y in Y)
    found[i]=Y
    json.dump(found,open('new18.json','w'))
    supp.update(contents(Y))
    break
  print(i,round(score[i],5),res,len(supp),round(time.time()-start,1),flush=True)
 for S,f in so.values():S.delete()
