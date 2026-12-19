from itertools import combinations,permutations
from time import time
import sys,collections
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
class Problem:
 def __init__(self,n):
  self.n=n;self.s=Solver(name='cadical195')
  self.V=V=IDPool()
  self.R=R=range(n)
  self.Z=Z=[dict() for _ in R]
  masks=range(1,1<<n)
  self.members=m=[[i for i in R if x>>i&1] for x in range(1<<n)]
  for i in R:
   for U in masks:
    if (U>>i&1) or U.bit_count()%2==0:continue
    Z[i][U]=V.id(('y',i,U))
   self.s.append_formula(CardEnc.equals(list(Z[i].values()),bound=1,vpool=V,encoding=EncType.seqcounter))
  for a,b,c in permutations(R,3):
   if a<min(b,c):self.s.add_clause([-Z[a][1<<b],-Z[b][1<<c],-Z[c][1<<a]])
  self.masks=masks;self.z=z={}
  for S in masks:
   if not 1<=len(m[S])<=n:continue
   z[S]=V.id(('must',S))
   self.s.add_clause([-z[S]]+[v for i in m[S] for U,v in Z[i].items() if 2*(U&S).bit_count()>U.bit_count()])
 def tryit(self,w,K,budget=500):
  sums=[0]*(1<<self.n);forced=[]
  for m in self.masks:
   sums[m]=sums[m&(m-1)]+w[(m&-m).bit_length()-1]
   if sums[m]>K and sums[m]-w[m.bit_length()-1]<=K:
    if m.bit_count()==1:return False
    forced.append(self.z[m])
  self.s.conf_budget(budget)
  r=self.s.solve_limited(assumptions=forced)
  if r:
   A=set(self.s.get_model())
   U=[next(j for j,k in D.items() if k in A) for D in self.Z]
   assert max(sums[m] for m in self.masks if all(2*(U[i]&m).bit_count()<=U[i].bit_count() for i in self.members[m]))<=K
   print('WIN',w,K,sum(w)/K,U,[self.members[u] for u in U],flush=True)
  return r
def parts(total,n,top,p=()):
 if total<n or total>top*n:return
 if n==1:yield p+(total,);return
 for i in range(min(top,total-n+1),(total+n-1)//n-1,-1):
  yield from parts(total-i,n-1,i,p+(i,))
def allowed(w,k):
 return w[1]+w[2]<=k
def main():
 s=time()
 for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
  d=Problem(n)
  print('start',n,time()-s,flush=True)
  for k in range((3*n)//8,min(19,int(sys.argv[3]))+1):
   tried=und=0
   for w in parts(8*k//3+1,n,k):
    if not allowed(w,k):continue
    tried+=1
    v=d.tryit(w,k)
    if v is None:und+=1
    if v:sys.exit()
   print(n,k,tried,und,'%.3f'%(time()-s),flush=True)
if __name__=='__main__':main()
