from orbit import *
from collections import defaultdict
import scipy.sparse as sp
from time import time
def data():
 W=orbits(4);S=sym(4)
 leaves=defaultdict(lambda : np.zeros(len(W),int))
 cyclic=defaultdict(lambda : np.zeros(len(W),int))
 for j,z in enumerate(W):
  for p,g,e in S:
   a,b,c,d,h,l=[g[z[k]] for k in e] # 01,02,12,03,13,23
   leaves[a,b,c,d][j]+=1
   cyclic[a,c,l,d][j]+=1
 A=np.array([6*y-sum(leaves[v[:-1]+(f,)] for f in colors) for v,y in list(leaves.items())])
 # traces cyclic symmetric for arbitrary adjacent swap
 C=np.array([y-cyclic[v[1],v[0],v[2],v[3]]for v,y in list(cyclic.items())])
 D=np.array([cyclic[a,a,b,b]-cyclic[a,b,a,b]for a,b in combinations(colors,2)])
 return np.array(W),A,C,D
def pack():
 W,A,C,D=data()
 for key,M in [('leaf',A),('comm',C),('norm',D)]:
  q=np.unique(M,axis=0);q=q[np.any(q,axis=1)]
  print(key,M.shape,'reduced',q.shape,flush=True)
  np.save('cm4'+key,q)
 np.save('cm4words',W)
def load():
 return tuple(np.load('cm4'+key+'.npy')for key in ['words','leaf','comm','norm'])
if __name__=='__main__':
 pack()
 W,A,C,D=load()
 for tag,B in [('full',C),('norm',D),('linear',D[:0])]:
  T=np.vstack([np.ones(len(W)),A,B]);b=np.eye(1,len(T)).ravel()
  r=linprog(D.sum(axis=0),A_eq=T,b_eq=b,options={'threads':1})
  print(tag,r.success,r.fun,flush=True)
  if r.success:print('comm',D@r.x,flush=True)
