import sys,itertools as it,json,time,collections
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType

class Test:
 def __init__(self, pattern, a):
  # rows consist of h, attached leaves, incident ordinary connectors. Uniform nonedges by default.
  self.pat=pattern;self.a=a
  self.t=1+max(t for h,k,ts in pattern for t in ts)
  self.h=[h for h,k,ts in pattern];self.b=len(self.h)
  self.L=[r for r,(h,k,ts) in enumerate(pattern) for _ in range(k)];self.f=len(self.L)
  self.n=self.f+self.t;self.K=self.f+self.a
  self.v=IDPool();self.m=Solver(name='cd195'); self.q=Solver(name='cd195'); self.iters=0
  self.allow={}
  for x in range(self.f,self.n):
   for y in range(x):
    self.allow[x,y]=self.v.id(('edge',x,y))
  # Proper coloring after deletion of a non-leaf or an individual leaf.
  for r in range(self.b+self.f):self.color(self.m,r)
  # No full coloring.
  self.color(self.q,-1)
  self.elist=list(self.allow.values())
 def color(self,S,delr):
  v=self.v.id;K=self.K; f=self.f; n=self.n
  def pair(x,i):return v((delr,x,i))
  def one(c):
   if not c: S.add_clause([]);return
   if len(c)<5:
    S.add_clause(c)
    for a,b in it.combinations(c,2):S.add_clause([-a,-b])
   else:S.append_formula(CardEnc.equals(c,1,vpool=self.v,encoding=EncType.seqcounter))
  for x in range(f,n):
   one([pair(x,i) for i in range(min(K,x+1))])
   for i in range(f+1,min(K,x+1)):
    S.add_clause([-pair(x,i)]+[pair(y,i-1) for y in range(f+i-f-1,x)])
   for y in range(x):
    e=self.allow[x,y]
    if y<f:S.add_clause([-pair(x,y),e])
    else:
     for i in range(min(K,y+1)):S.add_clause([-pair(x,i),-pair(y,i),e])
  active=delr>=0 and delr<self.b and self.h[delr]>1
  if active:
   # at least one non-anchor color is unused if forced by a mixed leaf
   q=v(('positive',delr))
   for x in range(f,n):
    for i in range(f):S.add_clause([-pair(x,i),q])
   if K>f:
    for x in range(K-1,n):S.add_clause([-q,-pair(x,K-1)])
   else:S.add_clause([-q])
   if not self.pat[delr][2] and self.pat[delr][1]>=self.h[delr]:S.add_clause([q])
  else:
   for x in range(f,n):
    for i in range(f):
     if i+self.b!=delr and delr!=-1:S.add_clause([-pair(x,i)])
   if delr>=self.b:S.add_clause([pair(x,delr-self.b) for x in range(f,n)])
   if delr!=-1 and K>f:S.add_clause([pair(x,K-1) for x in range(K-1,n)])
  if delr==-1:
   for x in range(f,n):
    for i in range(f):
     if K==f:S.add_clause([-pair(x,i)])
     else:
      for y in range(K-1,n):S.add_clause([-pair(x,i),-pair(y,K-1)])
  for r,(h,k,ts) in enumerate(self.pat):
   if r==delr:continue
   opts=[i for i in range(K) if i>=f or self.L[i]==r]
   def use(i):return v(('u',delr,r,i))
   if len(opts)<h:S.add_clause([]);continue
   S.append_formula(CardEnc.atleast([use(i) for i in opts],h,vpool=self.v,encoding=EncType.seqcounter))
   for i in opts:
    for x in range(f,n):
     if x-f not in ts and i<=x:S.add_clause([-use(i),-pair(x,i)])
 def run(self,limit=200,k=8):
  S=self.m;Q=self.q;start=time.process_time();cut=0
  ret='UNSAT'
  while S.solve():
   if self.iters>limit:ret='limit';break
   self.iters+=1
   model=S.get_model()
   ban=[-i for i in self.elist if model[i-1]<0]
   found=0
   while found<k and Q.solve(assumptions=ban):
    found+=1
    sol=Q.get_model()
    colors=list(range(self.f))
    for x in range(self.f,self.n):
     colors.append(next(i for i in range(min(x+1,self.K)) if sol[self.v.id((-1,x,i))-1]>0))
    bad=[-e for (x,y),e in self.allow.items() if colors[x]==colors[y]]
    S.add_clause(bad);ban.append(bad[-1]);cut+=1
   if not found:
    ret='candidate'
    print(json.dumps({'shape':self.pat,'a':self.a,'nonedges':[(x,y) for (x,y),e in self.allow.items() if model[e-1]>0]}),flush=True);break
  print(str(self.pat),self.a,ret,self.iters,cut,round(time.process_time()-start,3),flush=True)
  S.delete();Q.delete()
  return ret

def shape(name):
 if name.startswith('c'):
  return [(2,3,[])]*2+[(1,0,[i,(i+1)%k]) for k in [int(name[1:])] for i in range(k)]
 if name.startswith('p'):
  # q=2 with repeated parallel pairs
  return [(2,3,[])]*2+[(1,0,[i,i+1]) for i in range(0,int(name[1:]),2) for _ in range(2)]
 if name.startswith('d'):
  m=int(name[1:])
  return [(2,3,[])]+[(2,2,[0])]+[(1,0,[i,i+1]) for i in range(m-1)]+[(2,2,[m-1])]
 if name.startswith('t'):
  sizes=list(map(int,name[1:]));out=[];off=0
  for m in sizes:
   if m==0:out.append((2,3,[]));continue
   out.extend([(2,2,[off])]+[(1,0,[off+i,off+i+1]) for i in range(m-1)]+[(2,2,[off+m-1])]);off+=m
  return out
 raise ValueError(name)

if __name__=='__main__':
 for name in sys.argv[1:]:
  p=shape(name);t=1+max(u for h,k,ts in p for u in ts)
  print('check',name,t,flush=True)
  for a in range(1,t):
   if Test(p,a).run(420)=='candidate':break
