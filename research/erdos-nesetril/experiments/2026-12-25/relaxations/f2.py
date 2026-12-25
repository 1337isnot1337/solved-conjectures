from pw import *
from scipy.optimize import linprog
import numpy as np
from scipy.sparse import coo_matrix
import sys, warnings
warnings.filterwarnings('ignore', message='Unrecognized options detected')
N=int(sys.argv[1]); D=int(sys.argv[2]); K=int(sys.argv[3])
M=2*D*(D-1)
maxloss=M-K
table,labels=catalog()
size=sum(1 for n,g,r in labels if n<=N)
rows=[]; qpar=[]; rhs=[]; why=[]
ub=[]; zero=[]
def add(eq,info,q=None,ineq=False):
 rows.append(eq);rhs.append(0);qpar.append(q);why.append(info)
 if ineq:ub.append(len(rows)-1)
def one(n,g,r):
 for j0,j1,nbr in extensions(n):
  i=label(table,n+1,g|j0,r|j1)
  if i!=None:yield i,nbr,j1,j0
def two(n,g,r):
 new=bit(n,n+1)
 for a,b in states(ALL[n+2]^ALL[n]^new):
  if not a:continue
  i=label(table,n+2,g|a|new,r|b|new)
  if i!=None:yield i,a,b
def deg(n,g,u):
 return sum(1 for i in range(n) if i!=u and g&bit(u,i))
def rootloss(n,g,r,u,v):
 common=[i for i in range(n) if i!=u and i!=v and g&bit(i,u) and g&bit(i,v)]
 sees=[i for i in range(n) if i!=u and i!=v and g&(bit(i,u)|bit(i,v))]
 return D*len(common)+sum(1 for a,b in combinations(sees,2) if g&bit(a,b))
def getloss(n,g,r,u,v):
 eq=Counter();i=label(table,n,g,r);eq[i]=rootloss(n,g,r,u,v)*2
 for j,nbr,j1,j0 in one(n,g,r):
  if u in nbr and v in nbr:eq[j]+=2*D
  if u in nbr or v in nbr:
   eq[j]+=2*sum(1 for k in nbr if k!=u and k!=v and g&(bit(k,u)|bit(k,v)))
 for j,a,b in two(n,g,r):
  if a&(bit(u,n)|bit(v,n)) and a&(bit(u,n+1)|bit(v,n+1)):eq[j]+=1
 return eq
for i,(n,g,r) in enumerate(labels[:size]):
 if any(rootloss(n,g,r,u,v)>maxloss for u,v in PAIRS[n] if r&bit(u,v)):
  zero.append(i);continue
 if n<=N-1:
  li=list(one(n,g,r))
  for u in range(n):
   eq=Counter({i:deg(n,g,u)-D})
   for j,nbr,j1,j0 in li:
    if u in nbr:eq[j]+=1
   add(eq,('deg',i,u))
 if n<=N-2:
  eq=Counter({i:2*r.bit_count()})
  for j,nbr,j1,j0 in li:
   eq[j]+=2*j1.bit_count()
  for j,a,b in two(n,g,r):eq[j]+=1
  add(eq,('q',i),i)
  for u,v in PAIRS[n]:
   if not r&bit(u,v):continue
   eq=getloss(n,g,r,u,v)
   if n==2:objective=eq.copy()
   eq[i]-=2*maxloss
   add(eq,('loss',i,u,v),ineq=True)

zeros=set(zero)
for i,(n,g,r) in enumerate(labels[:size]):
 if i in zeros or n>N-2:continue
 ex=[z for z in one(n,g,r) if z[0] not in zeros]
 lookup=defaultdict(Counter)
 for j,nbr,j1,j0 in ex:
  for k,dbr,k1,k0 in ex:
   for aa,bb in [(0,0),(bit(n,n+1),0),(bit(n,n+1),bit(n,n+1))]:
    idx=label(table,n+2,g|j0|(k0<<n)|aa,r|j1|(k1<<n)|bb)
    if idx!=None and idx not in zeros:lookup[j0,j1,k0,k1][idx]+=1
 subs=[]
 for t in range(n):
  a=[z for z in ex if t in z[1]]
  subs.append([z for z in a if z[2]&bit(t,n)])
  for s0 in range(n):
   if s0==t:continue
   for f in range(2):
    for h in range(2):
     subs.append([z for z in a if (z[2] if f else z[3])&bit(t,n) and (z[2] if h else z[3])&bit(s0,n)])
 subs.extend([[z] for z in ex])
 seen=set()
 for sub in subs:
  tup=tuple((z[2],z[3]) for z in sub)
  if not sub or tup in seen:continue
  seen.add(tup)
  eq=Counter()
  for j,nbr,j1,j0 in sub:
   for k,dbr,k1,k0 in sub:
    eq.subtract(lookup[j0,j1,k0,k1])
  for t in range(1,D):
   for j,nbr,j1,j0 in sub:eq[j]+=2
   eq[i]=-t*(t+1)
   add(eq.copy(),('int',i,t,tup),ineq=True)

add({0:1},'root');rhs[-1]=1
c=np.zeros(size)
for j,a in objective.items():c[j]=a/2
bounds=np.full((size,2),[0.,np.inf]);bounds[zero,1]=0
I,J,W=[],[],[]
for i,row in enumerate(rows):
 for j,v in row.items():
  if v:I.append(i);J.append(j);W.append(v)
A=coo_matrix((W,(I,J)),shape=(len(rows),size)).tocsr()
Q=coo_matrix(([2]*sum(j!=None for j in qpar),([i for i,j in enumerate(qpar) if j!=None],[j for j in qpar if j!=None])),shape=A.shape).tocsr()
ev=np.setdiff1d(np.arange(len(rows)),ub)
print(A.shape,A.nnz,len(ub),len(zero),flush=True)
def solve(q):
 B=A-q*Q
 r=linprog(c,B[ub],np.array(rhs)[ub],B[ev],np.array(rhs)[ev],bounds=bounds,method='highs',options={'threads':1})
 if r.success:
  s=3*K//2-1/3
  slope=(1/(s-M)-1/(s-K))/(M-K)
  target=(1/(s-M)-2/q)/slope
  print(q,round(r.fun,4),'need',round(target,4),round(r.fun-target,4),flush=True)
 else:print(q,r.message[:45],flush=True)
 return r
for q in map(int,sys.argv[4:]): solve(q)
