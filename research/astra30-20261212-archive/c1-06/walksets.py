from itertools import combinations,product
from collections import Counter
import sys
sys.path.append('work/research/erdos-934-line-diameter')
from check import graph, bits, pairs, truncated_witt
from explore import np
def profile(n,edges,root=0,show=False):
 a=np.zeros((n,n),dtype=int);u,v=np.array(edges).T;a[u,v]=a[v,u]=1
 d=a.sum(axis=1).max();m=len(edges);e=edges[root]
 print(n,d,m)
 for k in range(1,8):
  z=np.linalg.matrix_power(a,k)[list(e)]
  t=z[:,np.array(edges)].sum(axis=(0,2))
  if k>=2:print('k',k,'factor to beat',d**(k+1)/m,'min',t.min(),'mean',round(t.mean(),2),'walks',sorted(Counter(z.flat).items()),'stats',sorted(Counter(t).items())[:6])
  if show and k==3:
   for b in sorted(Counter(t)):
    patterns=Counter(tuple(sorted(z[:,edges[i]].flat)) for i,q in enumerate(t) if q==b)
    print('  ',b,patterns)
if __name__=='__main__':
 triples=list(map(set,combinations(range(7),3)))
 profile(35,[(i,j) for i,j in combinations(range(35),2) if not triples[i]&triples[j]],show=True)
 import check
 check.line_check=lambda g,t:profile(len(g),pairs(g),show=True)
 truncated_witt()
