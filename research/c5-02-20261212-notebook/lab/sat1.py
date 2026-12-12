from two import *
import ast
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
def read():
 G={}
 for line in open('two.log').read().splitlines()[5:]:
  if '[' not in line:G[line]={};cur=G[line];continue
  i,j,V=line.split(' ',2);u,Vn=V.rsplit(' ',1);assert len(ast.literal_eval(u))==int(Vn);cur[ord(i)-97,ord(j)-97]=ast.literal_eval(u)
 return G
G=read()
def mapgate(i,h,r,s):return ((i*r+s)%11,11-h if r<0 else h)
def validg(z):
 P=g(z);I=sorted(sum(P,()))
 for i in I:
  yield i,[h for h in range(1,11) if all(feasible({i:[k]},P,{i:h}) for k in range(2,11))]
def tests(z,patt,conditional=False):
 A=dict(validg(z));p,g0=zip(*patt)
 for y in it.product(*(A[i] for i in p)):
  b=[]
  for (i,j),bad in G[z].items():
   if i not in p or j not in p:continue
   a,c=y[p.index(i)],y[p.index(j)]
   for x,u in bad:
    if (a<abs(x))==(x>0) and (c<abs(u))==(u>0):
     b.append((i,abs(x),j,abs(u)))
  if not b or conditional:yield tuple(zip(p,y,g0)),tuple(b)
def run(conditional=False):
 ID=IDPool();v=ID.id;s=Solver(name='g4')
 x=lambda i,h:v((i,h))
 for i in range(11):
  for j in range(1,11):x(i,j)
 y=lambda i,k:v(('y',i,k))
 for i in range(11):
  for k in range(2,11):
   a,b,c=x(i,k-1),x(i,k),y(i,k)
   for cl in [[-a,-b,-c],[a,b,-c],[a,-b,c],[-a,b,c]]:s.add_clause(cl)
 for d in range(1,6):
  for k,l in it.product(range(2,11),repeat=2):
   if not valid({0:[k],d:[l]}):
    for i in range(11):s.add_clause([-y(i,k),-y((i+d)%11,l)])
 @cache
 def both(a,b):
  d=v(('both',a,b))
  s.add_clause([a,-d]);s.add_clause([b,-d]);s.add_clause([d,-a,-b]);return d
 seen=set()
 for z in reps:
  print(z,'building',flush=True)
  for t in eqs(g(z)):
   ntest=0
   for qq,bb in tests(z,t,conditional):
    ntest+=1
    for r in [1,-1]:
     for off in range(11):
      c=[(-1)**b*x(*mapgate(i,h,r,off)) for i,h,b in qq]
      ys=[both(y((i*r+off)%11,k if r==1 else 12-k),y((j*r+off)%11,l if r==1 else 12-l)) for i,k,j,l in bb]
      q=tuple(sorted(ys)+sorted(c if c[0]>0 else [-a for a in c]))
      if q in seen:continue
      seen.add(q)
      s.add_clause(c+ys);s.add_clause([-a for a in c]+ys)
   print(ntest,end=' ',flush=True)
  print('size',s.nof_clauses(),flush=True)
 s.add_clause([x(0,1)])
 return ID,s,x,y
def examine(ID,s,x,y,lim=500):
 print('SAT?',s.solve(),flush=True)
 for bound in [1,2,3,4,5,6]:
  a=s.nof_vars()
  cap=CardEnc.atmost([y(i,k) for i in range(11) for k in range(2,11)],bound=bound,top_id=a,encoding=EncType.seqcounter)
  k=cap.nv+1
  for c in cap.clauses:s.add_clause(c+[-k])
  print('bound',bound,flush=True)
  counts=Counter()
  while sum(counts.values())<lim and s.solve(assumptions=[k]):
   A=set(s.get_model());d=[''.join(str(int(x(i,h) in A)) for h in range(1,11)) for i in range(11)]
   w=sum(1 for i in range(11) for h in range(2,11) if y(i,h) in A)
   r=sum(d[i][-1]==d[(i+5)%11][0] for i in range(11))
   counts[w,r]+=1
   if counts[w,r]<2:print(w,r,' '.join(d),flush=True)
   s.add_clause([(-1 if v in A else 1)*v for v in range(1,111)])
  print(counts,flush=True)
  if sum(counts.values())>=lim:break
  s.add_clause([-k])
if __name__=='__main__':
 import sys
 I,S,X,Y=run(len(sys.argv)>1)
 examine(I,S,X,Y)
