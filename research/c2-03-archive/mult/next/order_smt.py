from z3 import *
from itertools import permutations
import sys
r=int(sys.argv[1]); R=r-1; n=1<<r; V=n-1
W=[Real(f'w{i}') for i in range(n)]
s=SolverFor('QF_LRA'); v=Real('v')
s.add(W[0]==0,W[-1]==R+1+v,v*(R-1)>=1,v<=1)
if len(sys.argv)>2 and sys.argv[2]!='free':
 s.add(v*(R-1)==1)
a=(1-v)/(R-3)
for i in range(r):
 x=1<<i
 s.add(W[x]>=0,W[V]-W[V-x]<=r)
 if i: s.add(W[x]<=W[x//2])
 for M in range(n):
  if x&M: continue
  for j in range(i):
   y=1<<j
   if y&M: continue
   s.add(W[M+x]+W[M+y]<=W[M]+W[M+x+y])
if len(sys.argv)>3:
 if sys.argv[3]=='flat': s.add(W[1]==0)
 if sys.argv[3]=='small': s.add(W[1]<1+v)
 if sys.argv[3]=='big': s.add(W[1]>=1+v)
br=[0,1]+[1+a]*(R-3)+[1,0]
B=[sum(br[:j]) for j in range(r+1)]
def valid(p):
 S=[0]
 for x in p: S.append(S[-1]+x)
 return And(*[W[S[i]+x]-W[S[i]]+B[j]-B[i]<=r for j,x in enumerate(p,1) for i in range(j) if i<r-1 and j>=2])
for p in permutations([1<<x for x in range(r)]):
 if p[-1]<p[-2]: continue
 s.add(Not(valid(p)))
print('ready',r,sys.argv[2:],flush=True)
res=s.check()
print(res,flush=True)
if res==sat:
 M=s.model()
 print('v', M[v], 'a', M.eval(a))
 for i,w in sorted(enumerate(W),key=lambda z:z[0].bit_count()):
  print(''.join(chr(65+j) for j in range(r) if (i>>j)&1) or '-', M[w],float(M[w].as_fraction()))
