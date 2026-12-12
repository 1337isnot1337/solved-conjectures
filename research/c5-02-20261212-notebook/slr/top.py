from local import *
import json
def attempt():
 K=int(os.getenv('TOP',N))
 assert K in A
 states,byv,rows,freq=collect()
 rows={s:r for s,r in rows.items() if r[0]!=K}
 rows=minimal(rows)
 from pysat.card import CardEnc,EncType
 from pysat.solvers import Solver
 from pysat.formula import IDPool
 cap=len(A)-1
 pool=IDPool(start_from=len(states)+1)
 clauses=[list(s) for s in rows]+[[states[B*K,0,Q]]]
 Y={}
 for v,Lv in byv.items():
  y=pool.id(v);Y[v]=y
  clauses.extend([[-u,y]for u in Lv]);clauses.append(Lv+[-y])
  clauses+=CardEnc.atmost(Lv,1,vpool=pool,encoding=EncType.seqcounter).clauses
 clauses+=CardEnc.atmost(list(Y.values()),cap,vpool=pool,encoding=EncType.seqcounter).clauses
 if INT('ODD',0):
  for d in A:
   if d==1 or gcd(d,B*L)!=1 or K%d==0:continue
   aa=[y for v,y in Y.items() if v%d==0]
   bound=sum(j%d==0 for j in A)
   if len(aa)>bound:clauses+=CardEnc.atleast(aa,bound,vpool=pool,encoding=EncType.seqcounter).clauses
 sol=Solver(name='cadical195',bootstrap_with=clauses)
 for i in range(INT('LIM',10)):
  sol.conf_budget(INT('BUD',30000));r=sol.solve_limited()
  if not r:
   print(K,i,r,sol.accum_stats()['conflicts'],round(time.process_time(),3),file=sys.stderr,flush=True);break
  good=set(sol.get_model()); present=[v for v,y in Y.items() if y in good]; absent=[j for j in A if Y[B*j]not in good]
  t=[(v,a,b)for (v,a,b),x in states.items()if x in good and(v%B or a or b or v>B*N)]
  print(json.dumps([K,B,L,Q,absent,sorted(t)],separators=(',',':')),flush=True)
  sol.add_clause([-Y[v]for v in present])
if __name__=='__main__':attempt()
