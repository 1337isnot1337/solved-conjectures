"""Search over optional velocities and small phase intervals via exact integer point cuts."""
from math import gcd
from bisect import bisect
from collections import defaultdict
import sys,os,time,subprocess,resource
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from tube import mv
from fractions import Fraction
def env(k,d):return int(os.getenv(k,d))

def template(N,T,Q):
 data=mv(N,T,2,float(os.getenv('WIDTH','.79')))
 if T=='M':important={2,3,9,12,24,48,16,64,128}
 else:important={2,3,5,9,15,45,12,24,48,60,8,32,80,160}
 depth=env('DEPTH',8)
 mult=env('MULT',10)
 fixed=env('FIX',0)
 plus=env('PLUS',0)
 cases={}
 def put(v,c,b,r,optional):
  a=round((c%1)*4)%4
  key=(v,a)
  y=round(b*Q)
  R=min(Q-1,round(r*Q))
  if key not in cases: cases[key]=(y-R,y+R,y,optional)
 for v,(a,r) in data.items():
  c=round(a*4)/4
  b=(a-c)*(N+.0001)
  put(v,c,b,r,not fixed and v not in important and v>=2*(N+1-depth))
 if not fixed:
  for d in range(N+1-depth,N+1):
   if 2*d in important or 2*d not in data:continue
   for j in range(3,mult+1):
    if d*j in data or d*j%2:continue
    put(d*j,.5*(j%2),.25,.86,True)
  if plus:
   for d in range(N+1,N+1+plus):put(2*d,0,.22,.86,True)
 return cases

def gaps(chosen,M,R,full=0):
 # Sort arcs by left endpoint. At a break Rmax<=new left, all chosen arcs
 # miss Rmax. Work over two full copies to treat the seam.
 A=[]
 for v,c in chosen:
  st=-c-R
  st%=M
  for x in range(st,st+M*v,M):
   A.append((x/v,v,x))
 A.sort()
 # maximum of last right endpoint per velocity carried from previous turn
 a,b=max((((-c-R)%M-M+2*R,v) for v,c in chosen),key=lambda t:t[0]/t[1])
 out=[]
 for _,v,x in A:
  if x*b>=a*v:
   out.append((a,b))
   if full and x*b>a*v:
    out.append((x,v));out.append((x*b+a*v,2*v*b))
  y=x+2*R
  if y*b>a*v:a,b=y,v
 return out

class Menu:
 def __init__(self,N,Q,T):
  self.M=M=2*Q*N
  self.R=R=2*Q+env('EXPAND',1)
  self.Q=Q;self.N=N;self.T=T
  self.modes=template(N,T,Q)
  self.pool=IDPool()
  self.s=Solver(name=os.getenv("SOLVER","cadical195"))
  self.threshold={};self.byv=defaultdict(list);self.pick={}
  opts=[];nfixed=0
  self.C=0
  hint=[]
  for key,(l,h,y,optional) in self.modes.items():
   v,p=key
   assert h-l<R
   self.pick[key]=x=self.pool.id(('take',v,p))
   self.byv[v].append(x)
   if not optional:
    self.s.add_clause([x]);nfixed+=1
   else:
    hint.append(x if v<=2*N else -x)
    opts.append(x)
   self.threshold[key]=[]
  def card(ls,num,how=CardEnc.atmost):
   if not ls:return
   for a in how(ls,num,vpool=self.pool,encoding=EncType.seqcounter):self.s.add_clause(a)
  for v,L in self.byv.items():
   if len(L)>1:card(L,1)
  card(opts,N-1-nfixed,CardEnc.equals)
  more=[x for (v,p),x in self.pick.items() if v>2*N]
  if more:card(more,env('SWAPS',3))
  self.s.set_phases(hint)
 def le(self,key,u,lower=False):
  # P iff picked and h<=u. B iff picked and h>u.
  L=self.threshold[key]
  j=bisect(L,(u,))
  if j<len(L) and L[j][0]==u:return L[j][2 if lower else 1]
  x=self.pick[key];P=self.pool.id(('l',key,u));B=self.pool.id(('r',key,u))
  for a in ([P,B,-x],[-P,x],[-B,x],[-P,-B]):self.s.add_clause(a)
  if j:self.s.add_clause([-L[j-1][1],P])
  if j<len(L):self.s.add_clause([-P,L[j][1]])
  L.insert(j,(u,P,B))
  return B if lower else P
 def cut(self,x,d):
  # t=x/(d*M). Cover at t iff |v x/d + p*M/4 +2*h|_M < R.
  M=self.M;R=self.R
  C=[]
  for key,(l,u,y,optional) in self.modes.items():
   v,p=key
   b=(v*x+d*(M//4*p))%(M*d)
   if b*2>M*d:b-=M*d
   i=(-R*d-b)//(2*d)+1;j=(R*d-b-1)//(2*d)
   if i>u or j<l:continue
   if i<=l:
    if j>=u:
     if not optional:raise AssertionError(('missed fixed',key))
     C.append(self.pick[key])
    else:C.append(self.le(key,j))
   else:
    assert j>=u,(i,j,l,u,R)
    C.append(self.le(key,i-1,True))
  self.s.add_clause(C);self.C+=1
 def model(self,model):
  good=set(model)
  S=[]
  for key,(a,b,y,optional) in self.modes.items():
   if self.pick[key] not in good:continue
   for h,P,B in self.threshold[key]:
    if P in good:b=min(b,h)
    else:
     assert B in good
     a=max(a,h+1)
   assert a<=b
   v,p=key
   q=min(max(y,a),b) if env("MID",1)==0 else (a+b)//2
   S.append((key,q,a,b))
  assert len(S)==self.N-1
  return S
 def run(self,H,lim,bud):
  s=self.s;N=self.N;Q=self.Q;M=self.M;R=self.R
  t=time.process_time();count=tests=0;best=10**8;sol='LIMIT';alt=0;triggers=set()
  for count in range(lim):
   s.conf_budget(env('CONF',24000))
   ok=s.solve_limited()
   if not ok:
    sol='EMPTY' if ok is False else 'CONFLICTS'
    break
   S=self.model(s.get_model())
   chosen=[(v,p*(M//4)+2*q) for (v,p),q,a,b in S]
   cuts=gaps(chosen,M,R,env('FULL',1))
   if len(cuts)<best:
    best=len(cuts)
    print(N,Q,count,'cuts',len(cuts),'tests',tests,'omit',sorted(set(range(2,2*N+1,2))-{v for v,h in chosen}),'extra',[v for v,h in chosen if v>2*N],'C',self.C,'vars',self.pool.top,'t',round(time.process_time()-t,3),file=sys.stderr,flush=True)
   if not cuts and (R==2*Q or not gaps(chosen,M,2*Q)):
    print('FOUND',N,Q,chosen,flush=True)
    sol='OK'
    break
   for a,b in cuts:self.cut(a,b)
   key=tuple(key for key,q,a,b in S)
   if not cuts or len(cuts)<env('TEST',0) and key not in triggers:
    triggers.add(key);tests+=1
    data=[]
    for v,p in key:
     low,high,y,_=self.modes[(v,p)]
     # Search entire selected phase box and a little beyond.
     rad=min(.999,0. if low==high else max(float(os.getenv('RAD','.88')),(high-low+1)/(2*Q)))
     data.append(f'{v} {p/4+y/Q/(N+.00001):.15g} {rad:.12g}')
    print(f'{N}_{Q}_{count}',N-1,N+.00001,bud,*data,file=H.stdin,flush=True)
    reply=H.stdout.readline().strip();assert reply
    if env("VERBOSE",0):print('replay',tests,reply[:76],file=sys.stderr)
    if ' OK ' in reply:
     print('HIT',N,Q,reply,flush=True);sol='HIT';break
    if ' ? ' in reply:alt+=1
    # Experimental search, skip expensive choices over the budget.
    s.add_clause([-self.pick[key] for key,q,a,b in S if self.modes[key][3]])
    if tests>=env('MAXT',130):sol='MAXT';break
  print('result',N,Q,self.T,sol,count,'tests',tests,'budgets',alt,'best',best,'cuts',self.C,'vars',self.pool.top,'cpu',round(time.process_time()-t,3),s.accum_stats(),file=sys.stderr,flush=True)
  s.delete()
  return sol
if __name__=='__main__':
 import resource
 resource.setrlimit(resource.RLIMIT_STACK,(134217728,resource.getrlimit(resource.RLIMIT_STACK)[1]))
 with subprocess.Popen(['./hull',os.getenv('MODE','1')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)as H:
  for N in map(int,sys.argv[1:]):
   T=os.getenv('TYPE','V' if N>=80 else 'M')
   for Q in map(int,os.getenv('Q','8').split(',')):
    assert Q%2==0
    ans=Menu(N,Q,T).run(H,env('IT',140),env('BUD',140))
    if ans in ('OK','HIT'):break
  H.stdin.close()

