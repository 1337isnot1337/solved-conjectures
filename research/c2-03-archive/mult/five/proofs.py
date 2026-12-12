import z3; z3.set_param(proof=True)
from patterns import *
import collections
set_param(proof=True)
for mode in range(3):
 B=2-x/3;D=7-Q(99,100)*x-2*B
 s=solver(0,Q(201,100))
 w=profile(s,'A',11-B if not mode else (11 if mode==1 else Q(201,100)*x),11-B if mode==1 else 0)
 s.add(Not(condition(w,(B if not mode else 0,B if mode else 0,D))))
 print('run',mode,s.check(),flush=True)
 pf=s.proof()
 seen=set();stack=[pf];counts=collections.Counter(); first=True
 while stack:
  p=stack.pop()
  if p.get_id() in seen:continue
  seen.add(p.get_id())
  if str(p.sort())!='Proof':continue
  d=p.decl();counts[d.name()]+=1
  if d.name()=='th-lemma' and first:
   print(d.params(),str(p)[:500],flush=True);first=False
  stack.extend(p.children())
 print(counts,len(seen),flush=True)
