import numpy as np
from itertools import combinations
from collections import Counter
def q(w,i,j):
 a,b=sorted((i,j))
 return w[b*(b-1)//2+a]
def ps(w):
 return Counter(''.join(str(c) for c in sorted([q(w,i,j),q(w,i,k),q(w,j,k)]))for i,j,k in combinations(range(5),3))
def margins(w):
 p=ps(w)
 return sum(1 for i in ['013','023','014','124','025','125'] if i in p)
z=np.fromfile('O5.dat',np.uint8).reshape(-1,10);T=np.load('faceT.npy')
print(sorted(set(k for w in z[T] for k in ps(w) if len(set(k))==3)))
print(Counter(margins(w) for w in z[T]))
