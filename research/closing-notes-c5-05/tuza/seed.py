from itertools import *
from collections import Counter
F={'012','013','014','023','025','045','124','125','135','234'}
def ok(x,y,z):return len(set([x,y,z]))<=2 or ''.join(map(str,sorted([x,y,z])))in F
A={(i,j,k)for i,j,k in product(range(6),repeat=3) if ok(i,j,k)}
def wd(x,y):return (-(x//2+y//2))%3+3*(x%2^y%2^(x//2==y//2))
def ext(adj,n,v=()):
 if len(v)==n:yield v;return
 for x in range(6):
  if all((a,x,adj(i,len(v))) in A for i,a in enumerate(v)):
   yield from ext(adj,n,v+(x,))
def calc(adj,n):
 T=list(ext(adj,n))
 stats=Counter((sum(x<3 for x in t),len(set(t))) for t in T)
 print(n,len(T),stats)
 return T
if __name__=='__main__':
 import json
 T=calc(wd,6)
 print(*T[:4])
 for g in json.load(open('samples.json')):
  calc(lambda i,j:g[i][j],12)
