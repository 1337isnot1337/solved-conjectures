from math import comb, lcm, prod
from fractions import Fraction
from pathlib import Path
from runpy import run_path

resultant = run_path(str(Path(__file__).with_name('test-resultant.py')))
derivative, det, sylvester = (resultant[name] for name in ('derivative', 'det', 'sylvester'))
for h in range(2,11):
 for k in range(2,11):
  F=derivative(1,h);J=derivative(h+1,h+k)
  R=abs(det(sylvester(F,J)))
  a,b=h-1,k-1;N=a+b
  cols=[]
  for i in range(N):
   shiftsize,offset=(h,0) if i<b else (k,h)
   column_degree=i if i<b else i-b
   L=lcm(*range(1,shiftsize+1))
   col=[]
   for t in range(N):
    A=sum((-1)**(j-1)*(L//j)*comb(t+offset+shiftsize,shiftsize-j) for j in range(1,shiftsize+1))
    col.append(comb(t,column_degree)*A)
   cols.append(col)
  S=abs(det(cols))
  ratio=Fraction(S,R)
  for n in (ratio.numerator,ratio.denominator):
   for j in range(2,N+2):
    while n%j==0:n//=j
   assert n==1,(h,k,ratio)
print('81 determinant ratios have support only at small primes')
