from fractions import Fraction as F
from math import comb as C
from functools import cache
import sympy as S
@cache
def f(i,j):return F(C(2*i,i)*C(2*j+i,j),C(j+i,i))
for k in range(1,9):
 v=[(i,s-i) for s in range(k+1) for i in range(s+1)]
 m=S.Matrix([[f(i+u,j+w) for u,w in v] for i,j in v])
 print(k,m.is_positive_definite,m.det()>0,flush=True)
 if not m.is_positive_definite:break
