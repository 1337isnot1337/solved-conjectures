from sat import *
def run(n,mode='mono'):
 S=Solver(name='cadical195');V=IDPool();Z=range(n);p=time()
 def X(i,A):return V.id((i,A&~(1<<i)))
 for i in Z:
  for m in range(1<<n):
   if m>>i&1:continue
   a,b=X(i,m),X(i,(1<<n)-1-m)
   S.add_clause([a,b]);S.add_clause([-a,-b])
   for j in Z:
    if j!=i and not m>>j&1:S.add_clause([-a,X(i,m|1<<j)])
 A=1<<n
 added=0
 for st in range(10000):
  S.conf_budget(30000)
  res=S.solve_limited()
  if not res:break
  H=set(S.get_model());added=0
  for m in range(A//2):
   W=[X(i,m) if m>>i&1 else -X(i,m) for i in Z]
   err=sum(1<<i for i in Z if (W[i] in H))
   if any(err>>i&1 and X(i,err) in H for i in Z):continue
   added+=1
   S.add_clause([a for i,a in enumerate(W) if not err>>i&1]+[X(i,err) for i in Z if err>>i&1])
  if not added:break
 print(n,round(time()-p,2),res,st,added,S.accum_stats()['conflicts'],flush=True)
 if res and not added:
  w=[[m for m in range(1<<n) if not (m>>i&1) and X(i,m) in H and all(X(i,m^(1<<j)) not in H for j in Z if m>>j&1)] for i in Z]
  print(w,flush=True)
  return True
for n in range(3,11):
 if run(n):break
