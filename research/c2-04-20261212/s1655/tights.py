from cham4 import *
from fractions import Fraction
from collections import Counter
for j,z in enumerate(rays):
 L=[z]
 C=list(cycles(L,3))
 res=lpsetC(L,C)
 if not res.success:
  print(j, 'failed');continue
 print(j,''.join(map(str,z)),'gap',round(sum(z[1:])-res.fun,5),','.join(str(Fraction(float(x)).limit_denominator()) for x in res.x[:9]),flush=True)
 if abs(sum(z[1:])-res.fun)<1e-6:
  f,g,sig=cals(L)
  ys=res.ineqlin.marginals
  print('support',[(t,round(-v*2)) for t,v in zip(P,ys[:len(P)]) if v<-.001],[(t,round(-ys[i+1]*2,3)) for i,t in zip(range(len(P)+1,len(ys),2),C) if ys[i+1]<-.001])
