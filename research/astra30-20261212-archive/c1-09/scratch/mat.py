from pysat.solvers import Solver
from itertools import *
def inspect(n,edges,mat=True,bin=False):
  U=(1<<n)-1
  sets=[x for x in range(1,U+1) if x.bit_count()>=2 and (not bin or x.bit_count()%2==0)]
  sub={t:[x for x in sets if x&t==x] for t in range(1<<n)}
  with Solver(name='g3') as m:
    for e in edges:m.add_clause(sub[e])
    for x,y in combinations(sets,2):
      if not x&y:continue
      l=[-x,-y]
      if (x&y).bit_count()==1 or (bin and (x&y).bit_count()%2) or (x|y) in (x,y):m.add_clause(l)
      elif mat:
        for z in range(n):
          if x&y&(1<<z):m.add_clause(l+sub[(x|y)^(1<<z)])
    if not m.solve():return False
    return [''.join(chr(97+i) for i in range(n) if x>>i&1) for x in m.get_model() if x>0]
def masks(l):return [sum(1<<(ord(t)-97) for t in e) for e in l.split()]
if __name__=='__main__':
 L=masks('abc ade afg bdf beg cdg cef')
 E=[127^l for l in L]
 for t in [E,E+L[:1]]:
  for mat,bin in [(0,1),(1,0),(0,0)]:print(t,mat,bin,inspect(7,t,mat,bin))
