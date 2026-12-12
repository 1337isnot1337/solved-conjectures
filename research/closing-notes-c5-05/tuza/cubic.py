import numpy as np,scipy.optimize as op
from itertools import combinations
from seed import *
forb=np.array([x for x in combinations(range(6),3) if x not in A])
def p(x):
 return np.prod(x[forb],axis=1).sum()
def f(x):
 return p(x)/np.dot(x,x)
rng=np.random.default_rng(8)
if __name__=='__main__':
 print(forb)
 for _ in range(6):
  y=op.minimize(f,rng.normal(size=6),method='SLSQP',bounds=((-1,1),)*6,constraints={'type':'eq','fun':sum})
  print(y.x.round(4),y.fun)
