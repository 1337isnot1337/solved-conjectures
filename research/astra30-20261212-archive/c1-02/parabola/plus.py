from pysat.solvers import Solver
from itertools import combinations
from sys import argv
from time import monotonic

def trial(p,t,indep=1,cover=3,limit=5000):
 inv=lambda x:pow(x,-1,p)
 if t in (0,1,p-1) or (t*t+1)%p==0:return
 if (1-t*inv(-1))%p==0:return
 r=inv(t*t+1)
 a=[(1,1),(-(t+1)*r%p,-r%p),(t*(1-t)*r%p,-t*t*r%p)]
 clause=set()
 def forbid(vals):clause.add(tuple(sorted(set(-x for x in vals))))
 if indep:
  # Forbid overlapping differences of the three types.
  for (x,y),(X,Y) in combinations(a,2):
   u=X*inv(x)%p
   v=Y*inv(y*u)%p
   c=(v+u)*inv(2)%p;d=(v-u)*inv(2)%p
   for i in range(1,p):
    for j in range(1,p):
     s=(c*i+d*j)%p
     w=(c*j+d*i)%p
     if s and w:forbid([i,j,s,w])
     elif (x,y)==(1,1) and (s or w) and indep==2:
      forbid([i,j,s or w])
 T=[[[] for _ in range(p)] for l in range(3)]
 for u in range(1,p):
  for v in range(p):
   i=(v+t*u)%p
   j=(v-inv(t)*u)%p
   e=(i,j,u,v)
   if i and j and v:forbid(e)
   for idx,q in enumerate(e):
    other=tuple(sorted(set(e[:idx]+e[idx+1:])))
    if 0 in other:continue
    T[min(idx,2)][q].append(other)
 def sat(s,i):
  nonlocal p
  c=p
  flags={}
  for k in range(cover):
   for q in range(p):
    if i and k==2 and not q:continue
    ors=[q] if q else []
    for other in T[k][q]:
     if q in other:continue
     if other not in flags:
      c+=1
      flags[other]=c
      for x in other:s.add_clause([-c,x])
     ors.append(flags[other])
    s.add_clause(ors)
 start=monotonic()
 with Solver(name='cadical195',bootstrap_with=list(clause)+[(1,)]) as s:
  sat(s,1)
  s.conf_budget(limit)
  ok=s.solve_limited()
  if ok:
   A=[a for a in s.get_model() if 0<a<p]
   print(p,t,'SAT',A, 'shapes',a,flush=True)
   return A
  if ok is None:print(p,t,'timeout',round(monotonic()-start,2),flush=True)
if __name__=='__main__':
 indep,cover,start,end=map(int,argv[1:5])
 for p in range(start,end):
  if p<5 or any(p%d==0 for d in range(2,int(p**.5)+1)):continue
  for t in range(2,p-1):
   if (-pow(t,-1,p))%p<t:continue
   if trial(p,t,indep,cover):break
  else:print('end',p,flush=True)
