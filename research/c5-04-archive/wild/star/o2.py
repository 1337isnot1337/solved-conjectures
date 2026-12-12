from g import *
import os
import cvxpy as cp
C=math.comb
def setup(m,b,extra=0):
 eq=[({0:1},1)];ie=[]
 for (i,t),row in ex.items():
  c=Counter(row);c.pop(-1,None);c[i]-=[m,b][t];eq.append((c,0))
  if t and not extra:continue
  # max vertex/pair incidence per class 
  for k,lo,cap in [(1,(max(0,m-39) if not t else 0),[16,15][t]),(2,0,[3,7][t])]:
   if t and k==2:continue
   seen=set()
   for v in range(1,4096):
    if v.bit_count()!=k:continue
    y=Counter(row[j] for j,o in enumerate(sets[t]) if o&v==v)
    y.pop(-1,None);key=frozenset(y.items())
    if key in seen:continue
    seen.add(key)
    z=y.copy();z[i]-=cap;ie.append((z,0))
    if lo:y=Counter({j:-c for j,c in y.items()});y[i]+=lo;ie.append((y,0))
 # set of partition statuses counts
 inds=read('prob'); nv=N+15
 for h,z,u in inds:
  c=Counter({u:-C(4,h)*C(4-h,z)})
  for j,(a,t,_)in enumerate(inds):
   if a>=h and t>=z:c[N+j]=C(a,h)*C(t,z)
  eq.append((c,0))
 # bounds on degrees 
 if extra:
  # inequalities for moments of adjacency, with empirical data in extra=2
  # H simple below pair cap, max degree 16. 
  row=[{3:11880,4:23760},{3:5940},{6:5940,7:220*3*36},{6:5940},{9:11880,10:23760},{9:5940}]
  for p,k in [(0,12),(1,66),(4,12),(5,66)]:
   n=m if p<2 else b
   lo=(3*n)**2/k-3*n
   ie.append(({j:-v for j,v in row[p].items()},-lo))
   cap0=[50,70,0,0,65,55][p]
   if extra==2:cap0=[15,45,0,0,36,40][p]
   ie.append((row[p],lo+cap0))
 seen=set()
 for i,y0 in enumerate(P):
  if len(y0)<4:continue
  for mask in range(1<<4):
   emp=15^mask
   row=Counter()
   submask=emp
   while True:
    row[sub[i][submask|mask]]-=(-1)**submask.bit_count()
    if submask==0:break
    submask=(submask-1)&emp
   sk=frozenset(row.items())
   if sk not in seen:seen.add(sk);ie.append((row,0))
 for i in range(N):
  if len(P[i])<4:continue
  for j in range(4):ie.append(({i:1,sub[i][15^(1<<j)]:-1},0))
 return nv,eq,ie,inds
def opt(m,b,level=0,verbose=True):
 start=time.time()
 nv,eq,ie,inds=setup(m,b,level)
 print('setup',m,b,level,nv,len(eq),len(ie),time.time()-start,flush=True)
 so=solution(m,b)
 y=cp.Variable(nv)
 x=cp.multiply(y,np.r_[so,np.ones(nv-N)])
 E,f=mat(eq,nv);G,h=mat(ie,nv)
 cond=[E@x==f,G@x<=h,y>=0]
 for sh,n,p,T in thin(m,b):
  cond.append(cp.reshape(T@x[:N],(p,p),order='C')>>0)
 sc=np.array([([6,-9,-4,-1.5,0][t] if not a else 0)for a,t,u in inds])
 obj=cp.Minimize(10*sc@x[N:])
 L=cp.Problem(obj,cond)
 try:L.solve(verbose=verbose,solver='CLARABEL',max_iter=65,tol_gap_abs=1e-6,tol_gap_rel=1e-6,tol_feas=1e-7,max_threads=1)
 except Exception as e:print(e)
 print('opt',L.status,m,b,level,L.value,None if L.value is None else L.value*15400/30,time.time()-start,flush=True)
 if x.value is None:return
 X=x.value
 print('layout',np.round(X[N:]*15400,2))
 print('v',np.round([X[3]*11880+X[4]*23760+3*m-9*m*m/12,X[3]*5940+3*m-9*m*m/66,X[6]*11880+X[7]*23760-9*m*b/12,X[6]*5940-9*m*b/66,X[9]*11880+X[10]*23760+3*b-9*b*b/12,X[9]*5940+3*b-9*b*b/66],4))
 np.save(f's{m}_{b}_{level}.npy',X)
if __name__=='__main__':opt(*map(int,sys.argv[1:]))
