from ring import *
# label each occurrence by preferred arm, left/right depending on clockwise or ccw gap, or short neighbor
from pysat.solvers import Solver
from pysat.formula import IDPool
reps=['ai,bd,eh','ai,bd,fh','ai,be,cd,fh','aj,be,cd,fh','aj,be,cd,fi,gh']
def sym(p):
 for j in range(11):
  for r in [-1,1]:
   yield [tuple((j+r*x)%11 for x in y) for y in p]
def g(P):
 return [tuple(map(lambda a: ord(a)-97,p)) for p in P.split(',')]
ss=[]
for z in reps:
 for p in sym(g(z)):
  D={a:(b-a)%11 for x,y in p for a,b in [(x,y),(y,x)]}
  for t in eqs(p):
   ss.append([(a,D[a],b) for a,b in t])
def calc(ff):
 v=IDPool(); s=Solver(name='g4')
 for t in ss:
  c=[v.id(ff(i,d))*(-1)**b for i,d,b in t]
  s.add_clause(c);s.add_clause([-i for i in c])
 print('vars',v.top,s.nof_clauses(),end=' ')
 m=0;ori=set()
 while m<15000 and s.solve():
  B=s.get_model()
  x=''.join(str(int(i>0)) for i in B);ori.add(x)
  if m==0: print(''.join(str(int(v.id(ff(i,d)) in B)) for i in range(11) for d in [1,2,3,8,9,10]),end=' ')
  s.add_clause([-i for i in B]);m+=1
 print(m)
for ff in [lambda i,d:(i,0),lambda i,d:(i,1 if d in [1,10] else 0),lambda i,d:(i,d>5),lambda i,d:(i,min(d,11-d)),lambda i,d:(i,d if d in (1,10) else 0),lambda i,d:(i,d in [1,10],d>5)]:
 calc(ff)
