from itertools import combinations, permutations, product
from collections import Counter
import numpy as np
from scipy.optimize import linprog
B = {tuple(map(int,s)) for s in '012 013 014 023 025 045 124 125 135 234'.split()}
colors=range(6)
def ok(a,b,c):
 return len({a,b,c})<3 or tuple(sorted((a,b,c))) in B
allow=[[[ok(i,j,k) for k in colors] for j in colors] for i in colors]
def w6(x,y):
 i,e=divmod(x,2);j,f=divmod(y,2)
 return (-(i+j))%3+3*(e^f^(i==j))
def W(n=6):
 return [[w6(x,y) for y in range(n)] for x in range(n)]
def rows(G):
 tuples=[()]
 for i in range(len(G)):
  tuples=[a+(c,) for a in tuples for c in colors if all(allow[v][c][G[j][i]] for j,v in enumerate(a))]
 return tuples
def dual(G,verbose=False,ext=None):
 n=len(G)
 if ext is None: ext=rows(G)
 A=np.eye(6)[np.array(ext,dtype=int)].reshape(len(ext),6*n)
 C=np.kron(np.eye(n),np.ones((1,6)))
 mult=np.array([[sum(i!=j and G[i][j]==c for j in range(n)) for c in colors] for i in range(n)])
 res=linprog(-mult.flatten(),A_ub=-A,b_ub=np.zeros(len(ext)),A_eq=C,b_eq=np.zeros(n),bounds=(-1,1),method='highs',options={'threads':1})
 assert res.success
 if verbose:
  print(n,len(ext),round(-res.fun,3))
  if res.fun < -1e-6: print(np.round(res.x.reshape(n,6),3))
 return -res.fun
if __name__=='__main__':
 for n in range(2,7):dual(W(n),True)
