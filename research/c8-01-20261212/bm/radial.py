from core import *
from flint import fmpq as F
def con(s,a,b):
 # u=t,v=s*t
 def times(p,q):
  z=[Q([]) for j in range(len(p)+len(q)-1)]
  for i,g in enumerate(p):
   for j,h in enumerate(q):z[i+j]+=g*h
  return z
 y=Q(x)
 h=[2-2*y,(y-3)*(1+s)]
 d=times(h,h)
 for i in range(a+b):
  t=1 if i<a else s
  d=times(d,[y+1,(2-2*y)*t,(y-3)*t*t])
 return sum(z/(i+3) for i,z in enumerate(d))
for n in [0,1,2,5,9,20,40]:
 for j in [0,n//2,n]:
  fails=[]
  for i in range(11):
   d=con(F(i,10),j,n-j)
   if min(d)<0:fails.append((i,[l for l,x in enumerate(d) if x<0][:6]))
  print(n,j,fails[:3],fails[-1:],flush=True)
