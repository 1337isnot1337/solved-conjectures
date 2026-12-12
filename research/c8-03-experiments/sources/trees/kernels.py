import itertools as I,sys,time
from pysat.solvers import Solver
from pysat.formula import IDPool
r,n,b=map(int,sys.argv[1:])
V=range(n)
E=list(I.combinations(V,r))
T={e:list(I.combinations(e,b)) for e in E}
pool=IDPool()
v=pool.id
st=time.time()
with Solver(name='cadical195') as g:
 add=g.add_clause
 for e in E:
    add([-v(e)]+[v((e,a)) for a in T[e]])
    for a in T[e]:add([-v((e,a)),v(e)])
    for a,c in I.combinations(T[e],2):add([-v((e,a)),-v((e,c))])
 add([v((E[0],T[E[0]][0]))])
 for m in range(r-1,n+1):
    for S in I.combinations(V,m):
       outside=set(V)-set(S)
       add([v(e) for e in I.combinations(S,r)]+[v(('b',S,x)) for x in outside])
       for x in outside:
          for f in I.combinations(S,r-1):
             e=tuple(sorted(f+(x,)))
             add([-v(('b',S,x)),-v(e)]+[v((e,a)) for a in T[e] if x in a])
 print('start',n,r,b,g.nof_vars(),g.nof_clauses(),flush=True)
 sat=g.solve()
 print('end',n,r,b,sat,round(time.time()-st,2))
 if sat:
    M=set(g.get_model())
    P=[(e,a) for e in E for a in T[e] if v((e,a)) in M]
    print(len(P),P)
    for m in range(n+1):
      for S in I.combinations(V,m):
         if any(set(e)<=set(S) for e,a in P):continue
         assert any(all(x in a or x not in e or not set(e)<=set(S)|{x} for e,a in P) for x in set(V)-set(S))
