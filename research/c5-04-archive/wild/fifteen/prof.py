from setup import *
from full import cl
from sd2 import normgram
from scipy import sparse as sp
import clarabel as cb

def profiles():
 keys=[(h,d,y)for y in range(2)for h in range(16)for d in range(max(0,h-10),h//2+1)]
 L=[]
 for h,d,y in keys:
  v=24-h
  q,r=divmod(3*v,9)
  high=(v*v+8*v-9*q*q-r*(2*q+1))//2
  L.append(([1,0,0],[0,60,0],[0,0,10],[high,-60,0],
      [280-10*v,60,-10],[10*v,-120,30],[0,60,-30],[0,0,10]))
 L=np.array(L,float)
 pol=[];data=[]
 for row in read('pol.txt'):
  a,b,c,d1,e,*z=row
  w=np.zeros(N)
  w[z[::2]]=z[1::2]
  data.append(w)
  pol.append([h**a*d**b*y**e*np.array([int(c==0 and d1==0),60*c,10*d1])for h,d,y in keys])
 # graph masks
 mark,id1,R,id2,S=cl()
 poly=[];draw=[]
 for y0 in range(2):
  for i in range(3):
   for j in range(4):
    poly.append(np.array([L[u,4+j,:]*[10-h+d,h-2*d,d][i]*(y==y0)/2800 for u,(h,d,y) in enumerate(keys)]))
    markrow=[]
    for _,mask,_ in mark:
     a=0
     if (mask&31).bit_count()==i+j:
      for k,(s,t)in enumerate(combinations(range(5),2)):
       if ((mask>>s&1)+(mask>>t&1))==i and mask>>(5+k)&1==y0:a+=1
     markrow.append(a/10)
    draw.append(markrow)
 A=sp.block_diag(list(L[:,:4,:]),format='csc')
 B0=sp.block_diag(list(L[:,4:8,:]),format='csc')
 return keys,np.array(data),np.array(pol).reshape(len(pol),-1),np.array(poly).reshape(len(poly),-1),np.array(draw),sp.vstack((A,B0))
def solve(mode=4,cost="P"):
 keys,d,z0,O,J,ie=profiles()
 mark,id1,R,id2,S=cl()
 z=np.load('red.npz')
 s,W,b=z['s'],z['W'],z['b'];k=W.shape[1]
 G=np.zeros((N,1+k))
 G[s,:]=np.column_stack((b,W))
 m=k+len(mark)+3*len(keys)
 h=[];r=[];cones=[]
 def add(Y=None,T=None,L=None,kind='ie',dim=0):
  a=next(v.shape[0]for v in (Y,T,L)if v is not None)
  if Y is None:Y=np.zeros((a,k+1))
  if T is None:T=sp.csc_matrix((a,len(mark)))
  if L is None:L=sp.csc_matrix((a,len(keys)*3))
  U=Y[:,1:].copy()
  U[np.abs(U)<1e-11]=0.
  A=sp.hstack((sp.csc_matrix(U),sp.csc_matrix(T),sp.csc_matrix(L)),format='csc')
  v=Y[:,0]
  if kind!='ps':
   den=np.maximum(np.abs(v)+np.sqrt(np.array(A.multiply(A).sum(axis=1))[:,0]),1.e-8)
   A=sp.diags(1./den)@A
   v=v/den
  h.append(A);r.append(v)
  cones.append(cb.ZeroConeT(a)if kind=='eq'else cb.PSDTriangleConeT(dim)if kind=='ps'else cb.NonnegativeConeT(a))
 add(G[id1,:],-R,kind='eq')
 add(d@G,L=-z0,kind='eq')
 add(T=-J,L=O,kind='eq')
 add(G[s,:]);add(T=sp.eye(len(mark)))
 add(L=ie)
 from p15 import rows,types
 ys=np.array([[1,*rows(types[i])[:2]]for i in [0,3,4]])
 add(np.linalg.inv(ys).T@G[[0,15,14],:])
 for sh,m1,V in normgram(z):
  if mode>=len(sh):add(V,kind='ps',dim=m1)
 c=np.zeros(m)
 if cost=="P":c[k]=1.
 elif cost=="F":c[k:k+len(mark)]=[(1-(mm>>5).bit_count())*int(not mm&31)for v,mm,x in mark]
 elif cost=="R":c[k:k+len(mark)]=[int(not mm&31)for v,mm,x in mark]
 else:raise RuntimeError(cost)
 H=sp.vstack(h,format='csc');v=np.concatenate(r)
 print('program',m,H.shape,H.nnz,time.process_time(),flush=True)
 cfg=cb.DefaultSettings();cfg.max_threads=1;cfg.verbose=False;cfg.max_iter=65
 cfg.tol_gap_abs=cfg.tol_gap_rel=cfg.tol_feas=1.e-8
 solver=cb.DefaultSolver(sp.csc_matrix((m,m)),c,-H,v,cones,cfg)
 sol=solver.solve()
 print(sol.status,sol.obj_val,sol.r_prim,sol.r_dual,time.process_time())
 if sol.x is not None:
  X=np.array(sol.x);v=np.r_[1,X[:k]]
  x=np.r_[G@v,X[k:k+len(mark)]]
  display(x,[(z1,t)for z1,t,m0 in mark])
  ag=np.array([[0.,0.,0.]for j in range(6)])
  for (_,t,_),wt in zip(mark,x[N:]):
   n=(t>>5).bit_count()
   ag[(t&31).bit_count()]+=np.array([1,n,n*(n-1)//2])*wt
  print("loop0",ag[0],ag[0,0]-ag[0,1])
  np.savez('prof%d_%s.npz'%(mode,cost),x=x,v=v,extra=X[k+len(mark):])
if __name__=='__main__':solve(int(sys.argv[1]),sys.argv[2])
