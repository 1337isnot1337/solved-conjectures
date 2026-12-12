from z3 import *
from itertools import permutations,product,combinations
from fractions import Fraction as Q
import sys
from time import time
r=5; n=1<<r; V=n-1; pts=[1<<j for j in range(r)]
sets=[[x for x in range(n) if x.bit_count()==i]for i in range(r+1)]
orders=[tuple(p) for p in permutations(pts) if p[-1]<p[-2]]
x=Real('x')
def solver(lo=0,hi=0):
 s=SolverFor('QF_LRA')
 s.add(x>=lo,x<=hi)
 return s
def profile(s,name='A',ma=11,mi=0):
 W=[Real(f'{name}{i}') for i in range(n)]
 s.add(W[0]==0,W[-1]==16+x,W[1]>=mi,W[1]<=ma)
 for i in range(r):
  y=1<<i
  s.add(W[y]>=0,W[V]-W[V-y]<=11)
  if i: s.add(W[y]<=W[y//2])
  for M in range(n):
   if y&M: continue
   for j in range(i):
    z=1<<j
    if z&M:continue
    s.add(W[M+y]+W[M+z]<=W[M]+W[M+y+z])
 return W
def condition(W,B):
 b,c,d=B
 # B=(b,c,d,7-x-b-c-d,0)
 h=7-x*Q(99,100)
 P=[0,b,b+c,b+c+d,h,h]
 def ok(p):
  a,b,c,d,e=p
  S=[0,a,a+b,a+b+c,a+b+c+d,V]
  return And(*[W[S[i]+y]-W[S[i]]<=11-P[j]+P[i] for j,y in enumerate(p,1) for i in range(min(j,4))])
 return Or(*[ok(p) for p in orders])
def showmodel(s,W):
 m=s.model(); print('x',m[x]);print([[str(m[W[t]]) for t in row]for row in sets],flush=True)
def check(menu,lo=0,hi=0,ma=11,mi=0):
 s=solver(lo,hi);W=profile(s,'A',ma,mi)
 for B in menu:s.add(Not(condition(W,B)))
 t=time(); res=s.check();print('menu',menu,ma,res,str(round(time()-t,2)),flush=True)
 if res==sat:showmodel(s,W)
if __name__=='__main__':
 for p in [(0,2,3),(0,Q(3,2),4),(0,1,5),(0,3,1),(2,0,3),(3,0,2),(4,0,2),(1,0,5)]:
  check([p],ma=0)
