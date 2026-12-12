from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import sys, time, collections
def cases():
 for case in Path('z.clauses').read_text().strip().split('H ')[1:]:
  lines=case.strip().splitlines()
  yield int(lines[0]),list(map(int,lines[1].split())),list(map(int,lines[2].split())),[list(map(int,l.split())) for l in lines[3:]]
def feasible(clauses,n,threshold,limit):
 card=CardEnc.atmost(lits=list(range(1,n+1)),bound=threshold,encoding=EncType.totalizer,top_id=n)
 with Solver(name='cadical195',bootstrap_with=card.clauses) as sol:
  for cl in clauses:sol.add_clause([i+1 for i in cl])
  sol.conf_budget(limit)
  result=sol.solve_limited()
  return result,([j-1 for j in sol.get_model() if 0<j<=n] if result else []),sol.accum_stats()['conflicts']
def test(r,N,M,C,lim=30000):
 sizes=collections.Counter(map(len,C))
 assert all(any(M[i] in N for i in cl) for cl in C) or any(x not in M for x in N)
 best=22
 while True:
  status,hit,work=feasible(C,len(M),best-1,lim)
  if status!=True:break
  best=len(hit)
 print(r,len(M),sizes[1],sizes[2],best,work,status,flush=True)
if __name__=='__main__':
 for r,N,M,C in cases():test(r,N,M,C)
