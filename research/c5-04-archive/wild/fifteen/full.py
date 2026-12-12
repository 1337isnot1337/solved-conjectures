from setup import *
from itertools import permutations
from sd2 import normgram
from scipy import sparse as sp
import clarabel as cb
edges=list(combinations(range(5),2))
def flag(i,j):
 if i==j:return i
 return 5+edges.index(tuple(sorted((i,j))))
def cl():
 f=Path('starcls.pkl')
 if f.exists():return pickle.load(f.open('rb'))
 hg=pickle.load(open("anchor/anmap.pkl","rb"))
 perms=[[p[i] for i in range(5)]+[flag(p[i],p[j])for i,j in edges]for p in permutations(range(5))]
 hm=Counter(k for k in pr if k>=0 and B[k]<=2)
 mark=[]
 seen=set()
 for mask in range(32768):
  if mask in seen:continue
  W=[i for i in range(15)if mask>>i&1]
  seen.update(sum(1<<p[i]for i in W)for p in perms)
  v=Counter()
  z=mask
  while True:
   if pr[z]in hm:v[pr[z]]+=1
   if not z:break
   z=(z-1)&mask
  stars=[(mask>>i&1,sum(((mask>>j&1)|((mask>>flag(i,j)&1)<<4))<<m for m,j in enumerate(k for k in range(5)if i!=k)))for i in range(5)]
  data={}
  for idx,e,orbit in hg:
   for k in range(2):
    data[k,idx]=sum(1 for j,b in stars if j==k for x in orbit if b&x==x)/(5*len(orbit))
  mark.append((v,mask,data))
 r1=np.array([[v[j]/hm[j]for v,m,d in mark]for j in hm])
 r2=np.array([[d[k,i]for v,m,d in mark]for k in range(2)for i,e,q in hg])
 out=(mark,list(hm),r1,[(k,i)for k in range(2)for i,e,q in hg],r2)
 print('classes',len(mark),flush=True)
 pickle.dump(out,f.open('wb'))
 return out

def solve(mode=2,both=1,tol=1e-7):
 z=np.load('red.npz');s,W,b=z['s'],z['W'],z['b']
 g=np.column_stack((b,W))
 f=np.load('anchor/reduced.npz')['P'];size=len(f)//2
 G=np.zeros((N,f.shape[1]));G[s,:g.shape[1]]=g
 mark,id1,R,id2,S=cl()
 V=np.vstack([G[id1,:], f[[k*size+i for k,i in id2],:]])
 D=np.vstack([R,S])
 mat=sp.csc_matrix
 h=[];r=[];cones=[]
 n=f.shape[1]-1;m=n+len(mark)
 def add(U,sign=1,kind='ie',dim=0,E=None):
  if E is None:E=sp.csc_matrix((U.shape[0],len(mark)))
  vv=U[:,1:]*sign
  vv[abs(vv)<1.e-12]=0
  h.append(sp.hstack([sp.csc_matrix(vv),sp.csc_matrix(E)*sign],format='csc'))
  r.append(sign*U[:,0]);cones.append(cb.ZeroConeT(len(U))if kind=='eq'else cb.PSDTriangleConeT(dim)if kind=='ps'else cb.NonnegativeConeT(len(U)))
 def normal(U):
  return U/np.maximum(1.e-10,np.linalg.norm(U,axis=1)[:,None])
 add(V,kind='eq',E=-D)
 add(normal(G[s]))
 add(normal(f))
 add(np.zeros((len(mark),n+1)),E=sp.eye(len(mark)))
 from p15 import rows,types
 ys=np.array([[1,*rows(types[i])[:2]]for i in [0,3,4]])
 add(normal(np.linalg.inv(ys).T@G[[0,15,14],:]))
 for sh,m1,L in normgram(z):
  add(np.pad(L,((0,0),(0,n+1-L.shape[1]))),kind='ps',dim=m1)
 for k,sh,m1,L in pickle.load(open('anchor/anchorps.pkl','rb')):
  if k>both or len(sh)>mode:continue
  add(L,kind='ps',dim=m1)
 c=np.zeros(m);c[n]=1.
 H=sp.vstack(h,format='csc');v=np.concatenate(r)
 print('program',m,H.shape,H.nnz,time.process_time(),flush=True)
 cfg=cb.DefaultSettings();cfg.max_threads=1;cfg.verbose=True;cfg.max_iter=50
 cfg.tol_gap_abs=cfg.tol_gap_rel=cfg.tol_feas=tol
 solver=cb.DefaultSolver(sp.csc_matrix((m,m)),c,-H,v,cones,cfg)
 sol=solver.solve()
 print(sol.status,sol.obj_val,sol.r_prim,sol.r_dual,time.process_time())
 if sol.x is not None:
  X=np.array(sol.x);v=np.r_[1,X[:n]]
  x=np.r_[G@v,X[n:]]
  display(x,[(z1,y)for z1,y,d in mark])
  np.savez('a%d_%d.npz'%(mode,both),x=x,v=v,child=f@v)
if __name__=='__main__':solve(*map(int,sys.argv[1:]))

