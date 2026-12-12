from fractions import Fraction as F
from math import comb as C
from functools import cache
from flint import fmpq,fmpq_mat
@cache
def f(i,j):return fmpq(C(2*i,i)*C(2*j+i,j),C(j+i,i))
for k in range(6,16):
 v=[(i,s-i) for s in range(k+1) for i in range(s+1)]
 m=fmpq_mat([[f(i+u,j+w) for u,w in v] for i,j in v])
 d=m.det();print(k,d>0,flush=True)
 if d<=0:break
