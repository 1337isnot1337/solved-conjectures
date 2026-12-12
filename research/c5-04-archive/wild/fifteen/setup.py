from l import *
from pathlib import Path
from itertools import combinations
import pickle
def grph(cap=2):
 path=Path('class%d.pkl'%cap)
 if path.exists():return pickle.load(path.open('rb'))
 ms=[i for i,a in enumerate(pr) if a>=0 and B[a]<=cap]
 val={}
 unique=[]
 it=np.array(ms,dtype=np.int64); vals=pr[it].astype(np.int64)
 # full matrix of all incidence drawings, compress by bucket
 ids,inv=np.unique(vals,return_inverse=True)
 C=sp.coo_matrix((np.ones(len(ms),dtype=np.int32),(np.arange(len(ms)),inv)),shape=(len(ms),len(ids))).tocsr()
 for l in range(0,32768,256):
  w=np.arange(l,l+256,dtype=np.int64)
  d=(C.T@(((w[:,None]&it)==it).T).astype(np.int32)).T
  for mask,x in zip(w,d):
   if x.tobytes() in val:continue
   val[x.tobytes()]=len(unique)
   unique.append((Counter(dict(zip(ids,x))),int(mask)))
 pickle.dump(unique,path.open('wb'))
 return unique

def setup(full=True,cap=2,ine=2,fixed=None):
 cls=grph(cap)
 eq=[({0:1},1)];ie=[]
 useB=[i for i in range(N)if B[i]<=cap]
 if fixed:
  m,b=fixed
  for (i,t),row in ex.items():
   if B[i]+t>cap:continue
   c=Counter(row);c[i]-=(m,b)[t]
   eq.append((c,0))
 seen=set()
 for k,t,i,a,*z in read('rows'):
  if B[i]+t>cap:continue
  r=frozenset(zip(z[::2],z[1::2]))
  if r in seen:continue
  seen.add(r)
  (eq if full else ie).append((dict(r),0))
 seen=set()
 for i in useB:
  p=P[i]
  mask0=(1<<len(p))-1
  for mask in range(mask0):
   if (mask0^mask).bit_count()>ine:continue
   z=Counter()
   u=mask0^mask
   while True:
    z[sub[i][mask|u]]-=(-1)**u.bit_count()
    if not u:break
    u=(u-1)&(mask0^mask)
   w=frozenset(z.items())
   if w in seen:continue
   seen.add(w);ie.append((z,0))
 h=Counter(pr[k]for k in range(32768)if pr[k]>=0 and B[pr[k]]<=cap)
 for i,n in h.items():
  z={N+j:int(q[i])for j,(q,_) in enumerate(cls)if q[i]}
  z[i]=-n;eq.append((z,0))
 total=N+len(cls)
 sel=np.r_[useB,np.arange(N,total)]
 print('setup',len(useB),len(cls),len(eq),len(ie),flush=True)
 return eq,ie,cls,total,sel
def display(x,cls):
 print('p',np.round(x[:16],6),'M,N',round(455*x[1],3),round(5005*x[2],3))
 print('layout',[(bin(v),round(q,4))for (_,v),q in zip(cls,x[N:])if q>.01][:24],flush=True)
def lin(opt=1,cap=2,ine=2,nn=0,bb=0):
 eq,ie,cls,n,sel=setup(opt==1,cap,ine,(nn,bb)if nn else None)
 ee,d=mat(eq,n);ii,c=mat(ie,n)
 t=np.zeros(n);t[N]=1.
 res=so.linprog(t[sel],ii[:,sel],c,ee[:,sel],d,method='highs',options={'threads':1,'time_limit':100})
 print(res.message,res.fun,time.process_time())
 if res.x is not None:
  x=np.zeros(n);x[sel]=res.x
  display(x,cls)
  np.save('lin%s.npy'%opt,x)
if __name__=='__main__':lin(*map(int,sys.argv[1:]))
