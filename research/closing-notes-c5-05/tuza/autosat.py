from seed import *
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import time,sys,json,signal
def solve(n,gens,limit=35000,seconds=30):
 d=(n-1)//6
 E=list(combinations(range(n),2))
 vid=IDPool()
 orb={}
 R={}
 extra=[]
 for edge in E:
  if edge in orb: continue
  seq=[(edge,(0,1,2,3,4,5))]
  while seq:
   e,P=seq.pop()
   if e in orb:
    if orb[e][0]!=edge: raise ValueError
    extra+=[[-vid.id((edge,i))]for i in range(6) if P[i]!=orb[e][1][i]]
    continue
   orb[e]=(edge,P)
   R[e]=tuple(vid.id((edge,P.index(i))) for i in range(6))
   for h,q in gens:
    x,y=h[e[0]],h[e[1]]
    seq.append(((x,y)if x<y else(y,x),tuple(q[i]for i in P)))
 ban=[s for s in product(range(6),repeat=3) if s not in A]
 clauses=set(map(tuple,extra))
 for e in E:
  if orb[e][0]==e:
   clauses.add(R[e]);clauses.update((-x,-y)for x,y in combinations(R[e],2))
 for i,j,k in combinations(range(n),3):
  r,s,t=R[i,j],R[i,k],R[j,k]
  for a,b,c in ban:clauses.add(tuple(sorted((-r[a],-s[b],-t[c]))))
 # one constraint per vertex/color orbit
 done=set()
 for v in range(n):
  for c in range(6):
   if (v,c) in done: continue
   q=[(v,c)]
   while q:
    h=q.pop()
    if h in done:continue
    done.add(h)
    q += [(f[h[0]],p[h[1]])for f,p in gens]
   L=[R[min(w,v),max(w,v)][c]for w in range(n) if w!=v]
   if len(set(L))==len(L):
    cnf=CardEnc.atmost(L,d,vpool=vid,encoding=EncType.seqcounter)
   else:
    cnf=CardEnc.atmost(L,d,vpool=vid,encoding=EncType.totalizer)
   clauses.update(map(tuple,cnf.clauses))
 # exploit point symmetries when explicitly arranged
 if all(h[0]==0 and p==tuple(range(6)) for h,p in gens):
  # only ordering if specified cyclic orbits of equal length on nonspecial vertices
  pass
 t=time.process_time()
 with Solver(name='cadical195',bootstrap_with=clauses) as sat:
  f=0; r=None
  while f<limit and time.process_time()-t<seconds:
   sat.conf_budget(min(2500,limit-f))
   r=sat.solve_limited()
   f+=2500
   if r!=None:break
  print(n,len({a[0]for a in orb.values()}),r,sat.accum_stats()['conflicts'],round(time.process_time()-t,2),flush=True)
  if r:
   model=set(sat.get_model())
   G=[[-1]*n for _ in range(n)]
   for i,j in E:
    c=next(c for c in range(6)if R[i,j][c]in model)
    G[i][j]=G[j][i]=c
   assert all(row.count(c)==d for row in G for c in range(6))
   assert all((G[i][j],G[i][k],G[j][k]) in A for i,j,k in combinations(range(n),3))
   json.dump(G,open('YES%d.json'%n,'w'));exit()
def cyclic(n,k,b):
 h=[0]+[1+i//k*k+(i+1)%k for i in range(n-1)]
 v=tuple(3*(i//3)+(i+b)%3 for i in range(6))
 return h,v
def trans(n):
 return ([(i+1)%n for i in range(n)],tuple(range(6)))
def vector(p):
 return [([p*((i//p+dx)%p)+(i%p+dy)%p for i in range(p*p)],tuple(range(6)))for dx,dy in [(1,0),(0,1)]]
if __name__=='__main__':
 for n in (25,37,49,61):
  solve(n,[trans(n)])
  if n in (25,49):solve(n,vector(int(n**.5)))
 for n in (25,37):
  for k in (12,6,3):
   for b in (1,0):
    if b==0 and (n-1)//6%k:continue
    if k>3*((n-1)//6):continue
    print('cyc',k,b,flush=True);solve(n,[cyclic(n,k,b)],80000,18)
