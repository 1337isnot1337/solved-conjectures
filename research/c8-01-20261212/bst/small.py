from stab import *
from edgeerr import *
from functools import cache
from math import prod,comb
@cache
def hor(s,r):
 # l/s hor, total r+|s|
 n=r+sum(s)
 return [(n-sum(q),)+q for q in horiz(s) if n-sum(q)>=(s[0] if s else 0)]
@cache
def bstar2(s,p):
 if sum(p)<sum(s):return 0
 return sum(strips(l,p,False) for l in hor(s,sum(p)-sum(s)))
@cache
def types(high,u):
 return [p for j in range(2,high+1) for p in parts(j,u) if p[-1]!=1]
@cache
def rows(s,H):
 A=[];B=[];u=sum(s)
 for p in types(H,u):
  x=bstar2(s,p)
  y=aux(s,p)
  if y<x:raise Exception((s,p,y,x))
  v=x if (sum(p)-len(p))%2==0 else y-x
  if v:A.append((p,v))
 for p in [()]+types(u,u):
  v=lowerstar(s,p)
  if v:B.append((p,v))
 return A,B,strips(s,(1,)*u,False)
def est(s,H,a,b):
 u=sum(s)
 M,N,f=rows(s,H)
 S=0.
 for t in (False,True):
  z={j:a**j*(b**j+(1-b)**j)*((-1)**(j-1) if t else 1) for j in range(2,u+1)}
  S+=prod(1/(1-y) for y in z.values())*sum(m*prod(z[j]/(1-z[j]) for j in p) for p,m in N)/2
 S-=lowerstar(s,())
 S-=sum(v*prod(a**j*(b**j-(1-b)**j*(j%2==0)) for j in p) for p,v in M)
 return S/f
def go(a,b,H,U):
 x=(1-a)/a
 low,p,g=estab(a,b)
 low=1+(p*g-1)*(exp(2*x) if p*g>=1 else 1/(2*a-1))
 errs=coef(a,b)
 R=sum(errs[U:])
 m=[max((est(s,H,a,b),s) for s in parts(j)) for j in range(2,U+1)]
 M=[t*x**j for j,(t,q) in enumerate(m,2)]
 print(a,b,H,U,round(low-R-sum(M),4),'low',round(low,4),'tail',round(R,4),'errs',*[round(val,3) for val in M],flush=True)
if __name__=='__main__':
 import sys
 for h in [int(sys.argv[1])]:
  for a in [.7,.71,.73,.75,.77,.79,.81,.83]:
   for b in [1,.9,.8,2/3]:
    go(a,b,h,int(sys.argv[2]))
