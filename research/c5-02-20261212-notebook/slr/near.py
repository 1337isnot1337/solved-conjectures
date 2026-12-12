from fractions import Fraction as F
from math import gcd,lcm
from functools import lru_cache
from collections import defaultdict,Counter
import os,sys,itertools,time
INT=lambda k,d:int(os.getenv(k,d))
TU=lambda k,d:tuple(map(int,os.getenv(k,d).split(',')))
P=TU('P','2,3,5')
N=INT('N',59); B=INT('B',2); Q=INT('Q',2); C=INT('C',2)
denoms=TU('D','1,2,3,4,6'); L=lcm(*denoms)
PMAX=INT('PMAX',N*B)
def smooth(x):
 for p in P:
  while x%p==0:x//=p
 return x==1
A=[i for i in range(1,N+1) if smooth(i)]
V=[i for i in range(1,PMAX+1) if smooth(i)]
def collect(tau):
 states={};byv=defaultdict(list);rows={}; freq=Counter()
 def choice(v,a,beta):
  k=v,a,beta
  if k not in states:
   states[k]=len(states)+1;byv[v].append(states[k])
  return states[k]
 for j in A:
  m=B*j
  classes=defaultdict(list)
  X=lcm(*(Q*v for v in V))
  kk=defaultdict(set)
  for k in range(m):
   if gcd(k,j)==1:
    pairs=[]
    for v in V:
     if v>C*m:break
     num=(-v*k)%m
     if m//gcd(m,num) in denoms:pairs.append((v,num*L//m))
    kk[tuple(pairs)].add(k)
  for pairs,K in kk.items():
   # states cover every interval between distinct endpoints
   intervals=[]
   for v,a in pairs:
    for b in range(-INT_B,INT_B+1):
     l=max(-X,(-Q-b)*m*(X//(Q*v)));r=min(X,(Q-b)*m*(X//(Q*v)))
     if l>=r:continue
     intervals.append((l,r,choice(v,a,b)))
   events=defaultdict(list)
   for l,r,u in intervals:events[l].append(u);events[r].append(-u)
   T=set()
   for t,U in sorted(events.items()):
    for u in U:
     if u<0:T.remove(-u)
     else:T.add(u)
    if t==X:continue
    if not T:raise RuntimeError((j,K,t))
    assist={choice(m,0,b) for b in range(-Q,Q+1)} if j>=tau else set()
    rows.setdefault(frozenset(T|assist),(j,min(K),t,X))
   freq[j]+=1
 return states,byv,rows,freq
INT_B=INT('INT_B',Q*2)
def minimal(rows):
 byid=defaultdict(list);out={}
 for s,t in sorted(rows.items(),key=lambda x:len(x[0])):
  if any(c<=s for i in s for c in byid[i]):continue
  byid[min(s,key=lambda i:len(byid[i]))].append(s)
  out[s]=t
 return out
def sat(states,byv,rows):
 from pysat.card import CardEnc,EncType
 from pysat.solvers import Solver
 from pysat.formula import IDPool
 cap=len(A)-INT('GAIN',1)
 pool=IDPool(start_from=len(states)+1)
 clauses=[list(s) for s in rows]
 Y={}
 for v,Lv in byv.items():
  y=pool.id(v);Y[v]=y
  clauses.extend([[-u,y]for u in Lv]);clauses.append(Lv+[-y])
  clauses+=CardEnc.atmost(Lv,1,vpool=pool,encoding=EncType.seqcounter).clauses
 clauses+=CardEnc.atmost(list(Y.values()),cap,vpool=pool,encoding=EncType.seqcounter).clauses
 print('cnf',len(clauses),pool.top,flush=True)
 sol=Solver(name=os.getenv('SOLVER','cadical195'),bootstrap_with=clauses)
 if 'BUD' in os.environ:
  sol.conf_budget(INT('BUD',10000));result=sol.solve_limited()
 else:result=sol.solve()
 print(result,sol.accum_stats(),time.process_time(),flush=True)
 if result:
  good=set(sol.get_model())
  print('base absent', [j for j in A if Y[B*j] not in good])
  print('changes',sorted((str(F(v,B)),str(F(a,L)),str(F(b,Q))) for (v,a,b),x in states.items() if x in good and (v%B or a or b or v>B*N)))
def lp(states,byv,rows):
 import numpy as np
 from scipy.optimize import linprog
 from scipy.sparse import coo_matrix
 vlen=len(byv)
 i=[];j=[];v=[];b=[]
 for typ,sets in ((1,byv.values()),(-1,rows)):
  for S in sets:
   for x in S:i.append(len(b));j.append(x-1);v.append(typ)
   b.append(typ)
 a=coo_matrix((v,(i,j)),shape=(len(b),len(states))).tocsr()
 if INT('MIP',0):
  res=linprog(np.zeros(len(states)),__import__('scipy').sparse.vstack([a,np.ones(len(states))]),np.r_[b,len(A)-1],integrality=1,method='highs',options={'threads':1,'time_limit':INT('TIME',280),'disp':True})
  if res.x is None:print(res.message);return
  res.fun=res.x.sum()
 else:res=linprog(np.ones(len(states)),a,np.array(b),method='highs',options={'threads':1})
 print(res.message,res.fun,'gain',len(A)-res.fun,'time',time.process_time())
 print('frac',sum(x>1e-7 and x<1-1e-7 for x in res.x))
 if INT('PRINT',0):
  for (v,a,b),x in states.items():
   if res.x[x-1]>1e-6 and (v%B or a or b or v>B*N):
    print(str(F(v,B)),str(F(a,L)),str(F(b,Q)),round(res.x[x-1],4))
if __name__=='__main__':
 states,byv,rows,freq=collect()
 print(A,len(A),len(V),len(states),len(rows),sum(freq.values()),time.process_time(),flush=True)
 rows=minimal(rows)
 print('minimal',len(rows),time.process_time(),flush=True)
 if INT('LP',0):lp(states,byv,rows)
 else:sat(states,byv,rows)

