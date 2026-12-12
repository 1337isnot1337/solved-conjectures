from pysat.solvers import Solver
from mat import masks
from itertools import combinations
from strategic import bits
def test(n,E,dual=True):
 n+=n%2
 l=(1<<n)-1
 good=[e for e in range(1<<n) if e.bit_count()==n//2 and all(0<e&f<f for f in E)]
 print('good bases',len(good))
 with Solver(name='g3') as m:
  m.add_clause(good)
  H=set(good)
  for a in good:
   if dual:m.add_clause([-a,l^a])
   elif a==good[0]:m.add_clause([a]);m.add_clause([l^a])
   for b in good:
    for i in bits(a&~b):
     m.add_clause([-a,-b]+[a^i^j for j in bits(b&~a) if (a^i^j)in H])
  if not m.solve():return None
  return [e for e in m.get_model() if e in H]
L=masks('abc ade afg bdf beg cdg cef')
E=[127^l for l in L]+L[:1]
if __name__=='__main__':
 for c in (True,False):print(test(7,E,c))
