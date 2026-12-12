from a5 import graphs
from itertools import combinations
import sys
from pysat.solvers import Solver
def build(row,I):
 g=graphs[row-1];h=len(g);Z=1<<h
 N=[sum(1<<v for v in g[u]) for u in g]
 lr=[0]+[Z|x for x in N]
 left=lr+[N[v] for v in g if not (I>>v&1)]
 right=lr+[I]
 e=list(g.edges)
 a=h+1;b=a+len(left)
 for x,L in ((a,left),(b,right)):
  e.extend((x+i,v) for i,S in enumerate(L) for v in range(h+1) if S>>v&1)
 e.extend((a+i,b+j) for i,S in enumerate(left) for j,T in enumerate(right) if not (S&T))
 n=b+len(right)
 print(row,I,'c',len(e)-len(left)*len(right),'n',n,'edges',len(e),'h',h,'sides',len(left),len(right),flush=True)
 return e,n,a,b,h
def run(row,I,lim,solver):
 e,n,a,b,h=build(row,I)
 K=6
 col=lambda v,c:1+K*v+c
 order=[a,b,h]+sorted(range(h),key=lambda v:-sum(v in x for x in e))
 order+=sorted(set(range(n))-set(order))
 base=[]
 for j,v in enumerate(order):
  base.append([col(v,c) for c in range(K)])
  for c,d in combinations(range(K),2):
   base.append([-col(v,c),-col(v,d)])
  for c in range(1,K):
   base.append([-col(v,c)]+[col(u,c-1) for u in order[:j]])
 for u,v in e:
  for c in range(K):base.append([-col(u,c),-col(v,c)])
 with Solver(name=solver,bootstrap_with=base) as s:
  for z in range(3):
   s.conf_budget(lim)
   answer=s.solve_limited(assumptions=[col(h,z)])
   print('z',z,'answer',answer,'stats',s.accum_stats(),flush=True)
   if answer:
    mod=s.get_model()
    co=[next(i for i in range(K) if mod[col(v,i)-1]>0) for v in range(n)]
    assert all(co[u]!=co[v] for u,v in e)
    print(''.join(map(str,co)),flush=True)
    return
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 150000,sys.argv[4] if len(sys.argv)>4 else 'cadical195')
