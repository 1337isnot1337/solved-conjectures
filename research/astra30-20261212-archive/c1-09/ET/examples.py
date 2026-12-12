from analyze import *
import os
d={}
exec(open(os.environ['w']+'/research/research/erdos-pyber-tuza-rainbow-six-cycle/parity_triangle_hole_example.py').read().split('for i in range(12):')[0],d)
G12=[[ [3,4,2,5,0,1][d['hue'](i,j)] for i in range(12)]for j in range(12)]
for A in [W(),G12]:
 n=len(A); print(n)
 for r in range(3,7):
  print(r,sum(all(rainbow(A,x) for x in combinations(s,3))for s in combinations(range(n),r)))
 print(Counter(tuple(sorted((A[x][y],A[y][z],A[z][x])))for x,y,z in product(range(n),repeat=3) if len({A[x][y],A[y][z],A[z][x]})==3))
 print(Counter(A[x][y]for x,y,z in product(range(n),repeat=3) if len({A[x][y],A[y][z],A[z][x]})==1))
