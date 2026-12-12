from delta8 import *
import z3 as z
a,b,c,d=z.Ints('a b c d')
s=z.SolverFor('QF_LIA')
y=[sum(u*v for u,v in zip(r,(a,b,c,d)))for r in D]
s.add(a>0,b>a,c>b,d>c)
for i in (a,b,c,d):s.add(i%2==1)
s.add(z.Distinct(*[z.If(e<0,-e,e) for e in y]))
for i in range(4):s.add(y[i+4]>-a,y[i+4]<a)
for T,H in support():
  s.add(z.Or(*[sum(i*j for i,j in zip(row,(a,b,c,d)))==0 for row in H]))
  if s.check()==z.unsat:print('stop',T,flush=True);break
else:print(s.check(),s.model() if s.check()==z.sat else '')
