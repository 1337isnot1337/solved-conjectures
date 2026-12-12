from itertools import combinations
from pysat.solvers import Solver
def enum(A):
 while A:
  a=A&-A;yield a;A-=a
def sub(A):
 y=A
 while y>0:
  if y.bit_count()>=2:yield y
  y=(y-1)&A
def mask(t):
 return sum(1<<(ord(a)-97)for a in t)
def word(m):
 return ''.join(chr(96+t.bit_length()) for t in enum(m))
def matroid(F,n,show=False):
 # closure adding circuits outside F might be necessary
 C=[i for i in range(1<<n) if i.bit_count()>=2]
 with Solver('cadical195') as sat:
  for e in F:sat.add_clause(list(sub(e)))
  for e,f in combinations(C,2):
   if e&f in (e,f) or (e&f).bit_count()==1:
    sat.add_clause([-e,-f]);continue
   for v in enum(e&f):sat.add_clause([-e,-f,*sub((e|f)^v)])
  if sat.solve():
   R=[e for e in sat.get_model() if e>0]
   if show:print('yes',list(map(word,R)))
   return R
  if show:print('no')
def fano():
 return [127^sum(1<<(a-1) for a in (i,j,i^j)) for i,j in combinations(range(1,8),2) if i^j>j]
if __name__=='__main__':
 for n,F in [(5,[mask(e)for e in 'abc abd abe acde bcde'.split()]),(7,fano()),(7,fano()+[7]),(8,[mask(e) for e in 'abch abdg abef acde bcdf bceg bdeh'.split()])]:
  print(n,'family',list(map(word,F)))
  assert all((i&j).bit_count()!=1 for i,j in combinations(F,2))
  matroid(F,n,True)
