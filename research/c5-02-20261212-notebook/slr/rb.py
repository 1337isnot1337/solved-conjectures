from near import *
import json
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from pysat.formula import IDPool
def shrink(rows,byv):
 for _ in range(4):
  rows=minimal(rows)
  cols=defaultdict(set)
  for h,s in enumerate(rows):
   for x in s:cols[x].add(h)
  good=set()
  for v,G in byv.items():
   used=[]
   for x in sorted(G,key=lambda x:-len(cols[x])):
    if cols[x] and not any(cols[x]<=cols[y] for y in used):
     good.add(x);used.append(x)
  byv={v:[x for x in G if x in good] for v,G in byv.items() if any(x in good for x in G)}
  rows={frozenset(s&good):r for s,r in rows.items()}
 return rows,byv
def case(K,tau):
 t0=time.process_time()
 states,byv,rows,freq=collect(tau)
 if K:rows[frozenset([states[B*K,0,Q]])]=(-1,-1,-1,-1)
 rev={i:s for s,i in states.items()}
 rows,byv=shrink(rows,byv)
 pool=IDPool(start_from=len(states)+1)
 clauses=[list(s) for s in rows];Y={}
 def card(lits,bound):
  if len(lits)>bound:
   clauses.extend(CardEnc.atmost(lits,bound,vpool=pool,encoding=EncType.seqcounter).clauses)
 for v,g in byv.items():
  y=pool.id(v)
  Y[v]=y
  clauses.extend([[-u,y]for u in g]);clauses.append(g+[-y])
  card(g,1)
 card(list(Y.values()),len(A)-1)
 if INT('ODD',1):
  for d in A:
   if d==1 or gcd(d,B*L)!=1:continue
   ys=[y for v,y in Y.items()if v%d==0]
   c=sum(j%d==0 for j in A)
   if len(ys)<c:return
   card([-y for y in ys],len(ys)-c)
 # For every initial segment by odd factor, constrain avoidable expensive odd parts.
 ban=set(TU("BAN","0"))
 for v,g in byv.items():
  if v%B==0 and v//B in ban:
   clauses.extend([[-u] for u in g if rev[u][1]==0 and abs(rev[u][2])>=Q])
 sl=Solver(name=os.getenv('SOLVER','cadical195'),bootstrap_with=clauses)
 if INT('HINT',1):
  sl.set_phases([i if v%B==0 and a==b==0 else -i for i,(v,a,b) in rev.items()])
 for it in range(INT('LIM',30)):
  sl.conf_budget(INT('BUD',100000));r=sl.solve_limited()
  if not r:break
  good=set(sl.get_model());selected=[x for g in byv.values()for x in g if x in good]
  speed={rev[x][0] for x in selected}
  absent=[j for j in A if B*j not in speed]
  extras=[rev[x]for x in selected if rev[x][0]%B or rev[x][1:]!=(0,0)]
  print(json.dumps([K,B,L,Q,absent,sorted(extras)],separators=(',',':')),flush=True)
  if INT('ANGLE',0):
   sl.add_clause([x for g in byv.values()for x in g if rev[x][:2] not in {rev[y][:2]for y in selected}])
  else:sl.add_clause([-Y[v] for v in speed])
 print(K,N,tau,len(rows),len(byv),it,r,sl.accum_stats()['conflicts'],round(time.process_time()-t0,2),file=sys.stderr,flush=True)
 sl.delete()
if __name__=='__main__':case(INT('TOP',N),INT('TAU',N*2//3))

