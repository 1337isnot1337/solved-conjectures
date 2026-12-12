from hit import *
def new(N,M):
 s=Solver(name='cadical195')
 a=lambda v,c:5*v+c+1
 b=lambda i,c:5*len(N)+5*i+c+1
 n=len(N)
 for v,nei in enumerate(N):
  s.add_clause([a(v,c) for c in range(5)])
  for c in range(5):
   for d in range(c):s.add_clause([-a(v,c),-a(v,d)])
   for w in range(v):
    if (nei>>w)&1:s.add_clause([-a(v,c),-a(w,c)])
   if c>1:s.add_clause([-a(v,c)]+[a(w,c-1) for w in range(v)])
 for i,x in enumerate(M):
  s.add_clause([-b(i,0)]+[b(i,c) for c in range(1,5)])
  for c in range(1,5):
   for v in range(n):
    if (x>>v)&1:s.add_clause([-b(i,c),-a(v,c)])
 def get(T):
  if not s.solve(assumptions=[b(i,0) for i in T]):return []
  model=frozenset(t for t in s.get_model() if t>0)
  colors=[sum(1<<v for v in range(n) if a(v,c) in model) for c in range(5)]
  assert all(colors)
  hit=[i for i,x in enumerate(M) if all(x&c for c in colors[1:])]
  assert hit and set(hit).isdisjoint(T)
  return hit
 return s,get
def cost(N,M,T):
 A=[M[i] for i in T]
 m=len(A)
 def hood(x):
  y=0
  for i,z in enumerate(N):
   if x>>i&1:y|=z
  return y.bit_count()
 return 3*sum(x.bit_count() for x in N)//2+sum(2+2*x.bit_count()-hood(x) for x in A)-m*m
def run(r,N,M,C,target=21,limit=100):
 test,fn=new(N,M)
 cuts=0
 start=time.time()
 best=-10000;pick=[]
 card=CardEnc.atmost(lits=list(range(1,len(M)+1)),bound=target,encoding=EncType.totalizer,top_id=len(M))
 with Solver(name='cadical195',bootstrap_with=card.clauses) as sol:
  for cl in C:sol.add_clause([i+1 for i in cl])
  while cuts<limit:
   sol.conf_budget(50000)
   res=sol.solve_limited()
   if res!=True:break
   T=[j-1 for j in sol.get_model() if 0<j<=len(M)]
   clause=fn(T)
   if clause:
    C.append(clause);sol.add_clause([i+1 for i in clause])
   else:
    c=cost(N,M,T)
    if c>best:best,pick=c,T
    sol.add_clause([-i-1 for i in T])
   cuts+=1
 print(r, sum(z.bit_count() for z in N)//2,target, cuts,res, best if pick else None, round(time.time()-start,2),[M[i] for i in pick],flush=True)
 test.delete()
if __name__=='__main__':
 for r,N,M,C in cases():
  if not sys.argv[1:] or r in list(map(int,sys.argv[1:])):run(r,N,M,C)
