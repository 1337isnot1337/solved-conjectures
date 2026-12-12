from collections import Counter,defaultdict
import numpy as np, scipy.optimize as so,scipy.sparse as sp
import time,sys,math
def read(path):return [list(map(int,s.split()))for s in open(path)]
NP=read('pat')
P=[row[2:] for row in NP];A=[row[0]for row in NP];B=[row[1]for row in NP]
N=len(P);sub=read('sub')
ex={(i,t):np.array(z,dtype=int)for i,t,*z in read('ext')}
pr=np.loadtxt('prob',int)
assert not any(-1 in s for s in sub)
sets=[[i for i in range(4096)if i.bit_count()==k and (k==3 or i&1)] for k in (3,6)]
def sums(j):
 while True:
  yield j
  if not j:return
  j=(j-1)&x # not used
def mon(i,k):
 u=k
 while True:
  yield sub[i][u]
  if not u:break
  u=(u-1)&k
def inc(i,d):return Counter(ex[i,0][j]for j,m in enumerate(sets[0])if m&d==d)
def add(v,t):
 for k,b in t.items():v[k]+=b
def mat(rows,ncol):
 sz=sum(len(d)for d,x in rows)
 ijs=np.empty((2,sz),dtype=np.int32);data=np.zeros(sz,dtype=float)
 rhs=[]
 k=0
 for i,(d,x) in enumerate(rows):
  for a,v in d.items():
   ijs[:,k]=(i,a);data[k]=v;k+=1
  rhs.append(x)
 return sp.coo_matrix((data,(ijs[0],ijs[1])),shape=(len(rows),ncol)).tocsr(),np.array(rhs)
def constraints(m,b,cap=27):
 eq=[({0:1},1)];ie=[]
 for (i,t),row in ex.items():
  c=Counter(row);c[i]-=[m,b][t];eq.append((c,0))
  if t:continue
  roots={tuple((p>>v)&1 for p in P[i]):v for v in range(12)}
  for v in roots.values():
   y=inc(i,1<<v);u=y.copy();u[i]-=cap
   ie.append((u,0))
   u=Counter({j:-z for j,z in y.items()});u[i]+=max(0,m-57);ie.append((u,0))
 seen=set()
 for i,p in enumerate(P):
  limit=(1<<len(p))-1
  for mask in range(limit):
   z=Counter()
   u=limit^mask
   while True:
    z[sub[i][mask|u]]-=(-1)**u.bit_count()
    if not u:break
    u=(u-1)&(limit^mask)
   w=frozenset(z.items())
   if w in seen:continue
   seen.add(w);ie.append((z,0))
 # entire partition distribution with no successful layout assumed
 ids={};cls=[];vs=[i for i,j in enumerate(pr)if j!=-1]
 for mask in range(128):
  v=Counter(pr[k] for k in vs if k&mask==k)
  key=frozenset(v.items())
  if key in ids:continue
  ids[key]=len(cls);cls.append((v,mask))
 z=Counter(pr[k]for k in vs)
 for i,c in z.items():
  row={N+j:v[i]for j,(v,_) in enumerate(cls) if v[i]};row[i]=-c
  eq.append((row,0))
 # vertex degree distribution
 off=N+len(cls)
 def choose(d,k):return math.comb(d,k)
 deg=[(k,d)for k in range(4) for d in range(max(0,18+3*k-75+m),min(cap,18+3*k)+1)]
 eq.append(({off+j:k for j,(k,d) in enumerate(deg)},3))
 for l in range(5):
  row=Counter()
  for i in range(12):
   for j,r in enumerate(sets[0]):
    if r>>i&1:pass
  for i in [j for j in range(N) if A[j]==l and not B[j]]:
   if not l:c=12
   else:
    common=4095
    for p in P[i]:common&=p
    c=common.bit_count()*counts[i]
   row[i]=c
  for j,(k,d)in enumerate(deg):row[off+j]=-choose(d,l)
  eq.append((row,0))
 return eq,ie,cls,deg
counts=[0]*N;counts[0]=1
for (i,t),row in ex.items():
 for j,k in Counter(row).items():
  if i!=j and (t==0 or not A[i]):counts[j]+=counts[i]*k//1
for j in range(N):
 counts[j]//=math.factorial(A[j])*math.factorial(B[j])
def solve(m,b,cap=27,extra=[]):
 eq,ie,cls,deg=constraints(m,b,cap)
 off=N+len(cls);nv=off+len(deg)
 print('problem',m,b,cap,len(eq),len(ie),len(cls),len(deg),flush=True)
 Aeq,beq=mat(eq,nv)
 c=np.zeros(nv);c[N]=1.
 Aie,bie=mat(ie+extra,nv)
 bounds=[(0,1)]*off+[(0,12)]*len(deg)
 st=time.time()
 r=so.linprog(c,Aie,bie,Aeq,beq,bounds=bounds,method='highs',options={'threads':1})
 print(r.message,'opt',r.fun,'time',time.time()-st,flush=True)
 if not r.success:return r
 def layout(u,v):
  return sum(r.x[N+j]for j,(d,w) in enumerate(cls) if (w&15).bit_count()==u and (w>>4).bit_count()==v)
 print(np.rint(np.array([[layout(u,v)*15400 for v in range(4)] for u in range(5)])))
 print('degrees',[(t,round(x,2)) for t,x in zip(deg,r.x[off:]) if x>1e-4],flush=True)
 np.save('x%d.npy'%m,r.x);return r
if __name__=='__main__':
 for m in list(map(int,sys.argv[1:])):solve(m,96,27)
