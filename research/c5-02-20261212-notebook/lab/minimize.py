from sat1 import *
from sat2 import restrict
from random import Random
def form_sat(constraints=True):
 id=IDPool(); v=id.id
 s=Solver(name='g4')
 x=lambda i,h:v((i,2*((h-1)//2)+1))
 for i in range(11):
  for h in range(1,11,2):x(i,h)
 y=lambda i,k:v(('y',i,k))
 for i in range(11):
  for k in range(3,11,2):
   a,b,c=x(i,k-1),x(i,k),y(i,k)
   for cl in [[-a,-b,-c],[a,b,-c],[a,-b,c],[-a,b,c]]:s.add_clause(cl)
 if constraints:
  for d in range(1,6):
   for k,l in it.product(range(3,11,2),repeat=2):
    if not valid({0:[k],d:[l]}):
     for i in range(11):s.add_clause([-y(i,k),-y((i+d)%11,l)])
 restrict(id,s,x,y)
 s.add_clause([y(0,3),y(0,5)])
 return id,s,x,y
def restrictions():
 C={}
 for z in reps:
  for t in eqs(g(z)):
   for qq,bb in tests(z,t,False):
    pp=tuple((i,2*((h-1)//2)+1,b) for i,h,b in qq)
    sym=set()
    for r in [1,-1]:
     for off in range(11):
      tt=tuple(sorted((a,2*((h-1)//2)+1,b) for i,l,b in pp for a,h in [mapgate(i,l,r,off)]))
      sym.add(tuple((i,h,b^tt[0][2]) for i,h,b in tt))
    C.setdefault(min(sym),(z,qq,sym))
 return list(C.values())
def minimize(C,constraints=True):
 I,s,x,y=form_sat(constraints)
 D={}
 for i,(z,qq,sym) in enumerate(C):
  j=I.id(('sel',i));D[j]=i
  for t in sym:
   c=[(-1)**b*x(i,h) for i,h,b in t]
   s.add_clause(c+[-j]);s.add_clause([-a for a in c]+[-j])
 print('num selectors',len(D))
 models=[]
 while s.solve(assumptions=list(D)):
  m=set(s.get_model())
  w=[''.join(str(int(x(i,h) in m)) for h in range(1,11,2)) for i in range(11)]
  models.append(w)
  s.add_clause([(-1 if j in m else 1)*j for j in range(1,56)])
  if len(models)<12:print('m',' '.join(w),flush=True)
  if len(models)>500:break
 print('models',len(models),flush=True)
 if len(models)>500:return
 pool=set(s.get_core());print('core',len(pool))
 for t in list(pool):
  if t in pool and not s.solve(assumptions=list(pool-{t})):pool=set(s.get_core())
 print('minimal',len(pool))
 print(*[C[D[j]][:2] for j in pool],sep='\n')
 return [C[D[j]][:2] for j in pool]
if __name__=='__main__':
 C=restrictions()
 for u in [0,1]:
  r=minimize(C,u);open(f'pool{u}','w').write(repr(r))
