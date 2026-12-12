from bounds import *
from scipy import sparse
import cvxpy as cp
C0=[c for c in allc if c[0]>=c[1]]
def ingredients():
 P=clsdata()
 P=P.astype(np.int32)
 coeff=[]
 for c in C0:
  W=np.zeros((16*16,len(P)))
  i,j=np.where((P[:,:,:3]==c).all(axis=2))
  for a in range(3):
   for b in range(3):
    if a==b:continue
    np.add.at(W,(16*P[i,j,3+a]+P[i,j,3+b],i),1/120)
  coeff.append(sparse.csr_matrix(W))
 return coeff
def pairmoments():
 _,W,K,_=typespec()
 K=(K+K.transpose((0,2,1)))/200200
 K=K*210+np.stack([np.diag(p.sum(axis=1)*15)for p in K])
 vals=np.column_stack((np.ones(24)/15,W[:,6:9],W[:,9:]/84))
 Gram=vals.T@K@vals
 return Gram
def test(mode=1,strong=1):
 P,W,K,omit=typespec()
 M=P@W
 hh=np.array([[int(k>>j&1)for j in range(4)]for k in range(16)])
 I=np.eye(16)
 simpletypes=[i for i,z in enumerate(prof.cycles)if z[0]!=4 and 6 not in z[1:]]
 G=pairmoments()[simpletypes]
 Dfull=np.loadtxt("../merge/h1.txt").reshape(11,4,4)[simpletypes]/100100
 ALLD=0;Ms=[]
 cyc=cp.Variable(len(G),nonneg=True)
 probs=cp.Variable(len(grph(4)),nonneg=True)
 T=0
 conditions=[cp.sum(cyc)==1,cp.sum(probs)==1]
 if os.environ.get("NO44"):conditions.append(cyc[-1]==0)
 for c,H in zip(C0,ingredients()):
  a,b,e=c
  h0=M[(M[:,6:9]==c).all(axis=1)&~omit,9:]
  A=np.unique(spatial.ConvexHull(np.unique(h0,axis=0)).equations.round(10),axis=0)
  # W represents disjoint, Z represents second moments of histogram
  Y=cp.Variable((16,16),symmetric=True)
  conditions.append(cp.vec(Y,order='F')==H@probs)
  d=cp.sum(Y,axis=1);r=cp.sum(d)
  Z=cp.Variable((16,16),symmetric=True)
  J=cp.diag(d)
  S=np.column_stack((np.tile([1,*c],(16,1)),hh))
  T+=S.T@Z@S
  if a!=b:
   S=S[:,[0,2,1,3,4,6,5,7]]
   T+=S.T@Z@S
  conditions.extend([Z>=0,cp.sum(Z,axis=1)==d])
  conditions.extend([cp.bmat([[cp.reshape(r,(1,1),order='C'),d[None,:]],[d[:,None],Z]])>>0])
  if mode:
   conditions.extend([4*Z-5*Y+J>>0,2*Y+J-3*Z>>0])
  if mode>=2:
   R=cp.Variable((16,16),symmetric=True)
   Q=(84*Z-J-20*Y-18*R)/45
   conditions.extend([R>=0,Q>=0,cp.sum(R,axis=1)==d])
   # S9 Johnson scheme on triples
   from levels import forward
   for t in (1,2,3):
    conditions.append(sum(float(f)*mat for f,mat in zip(forward(9,3,3)[t],[Y,Q,R,J]))>>0)
  Ms.append((Q,R))
  DE=hh.T@(84*(2*J+18*R-20*Y))@hh
  ALLD+=DE
  if a!=b:ALLD+=DE[[0,2,1,3],:][:,[0,2,1,3]]
  if strong:
   V=(A[:,:4]@hh.T)*84+A[:,4,None]
   conditions.extend([V@Z<=0])
   if strong>=2:
    conditions.extend([V@Z@V.T>=-1.e-9])
   for f,t in [(hh[:,0]*hh[:,3],4*e),(hh[:,1]*hh[:,3],b),(hh[:,2]*hh[:,3],a)]:
    if t:conditions.append(84*f@Z>=t*d)
  if c==(0,0,0):
   # at least 28 distinct blocked triples
   conditions.append(84*Z[0,:]<=56*d)
   if mode>=2:
    # blocker: any triple disjoint from two unblocked ones must be blocked 
    conditions.extend([2*Y[0,0]<=d[0]])
   h=hh.sum(axis=1)
   u=np.r_[0,np.ones(15)]
   k=84*(r-d[0])
   m=84*h@d
   v=84*84*(u@Z@u)
   nd=840*(u@Y@u)
   rp=30*k-840*r-2*nd
   mp=756*u@R@u
   H1=84*(2*J+18*R-20*Y)
   e1=H1[0,0]
   ef=h@H1@h
   import pickle
   bag=pickle.load(open('../../hmark/n33/costsR.pkl','rb'))
   bag[40].append((0,150,20))
   entries=[]
   for n in range(28,68):
    for rmin,mmin,dmin in bag.get(n,[(0,9*n-216,0)]):
     entries.append((n,rmin,mmin,max(dmin,840-28*n+rmin+2*mmin)))
   ni,ri,mi,di=np.array(entries,dtype=float).T
   bvar=cp.Variable(len(ni),nonneg=True)
   conditions.extend([cp.sum(bvar)==r,ni@bvar==k,(ni**2)@bvar==v,rp>=ri@bvar,mp>=mi@bvar,e1>=di@bvar,k<=m])
   # multiset degrees dominate filling a minimal cover
   extra=np.array([max(i,0)for i in range(40,68)],dtype=float)
   w0=cp.Variable(len(extra),nonneg=True)
   conditions.extend([cp.sum(w0)==r,extra@w0==m,(extra**2)@w0==7056*h@Z@h])
   diagnostics=[r,k,m,rp,mp,e1,ef,nd,84*d[0]]
   artifacts=[Y,Z,R,bvar,w0]
  if a==b:
   idx=[(v&9)+((v&2)*2)+((v&4)//2) for v in range(16)]
   conditions.extend([Z==Z[idx,:][:,idx],R==R[idx,:][:,idx]])
 conditions.append(T==sum(w*q for w,q in zip(cyc,G)))
 conditions.extend([ALLD==sum(w*q for w,q in zip(cyc,Dfull)),probs[0]==0])
 from mjb import collect
 extra,T0=collect(Ms,probs,conditions,int(os.getenv("MODE","0")))
 import sys
 sys.path.insert(0,os.path.abspath("marked"))
 os.chdir("marked")
 from junction import impose
 lifted=impose(T0[:,1:]@extra+T0[:,0],cyc,conditions)
 os.chdir("..")
 pr=cp.Problem(cp.Minimize(0),conditions)
 print('dims',len(conditions),len(G),time.process_time(),flush=True)
 pr.solve(solver='CLARABEL',verbose=True,max_threads=1,static_regularization_constant=2.e-7,iterative_refinement_max_iter=15,max_iter=65,tol_gap_abs=1.e-7,tol_feas=1.e-7,tol_gap_rel=1.e-7)
 print('status',pr.status,pr.value,time.process_time(),flush=True)
 if probs.value is not None:
  print('cycles',np.round(cyc.value,6),flush=True)
  print("diag",np.round([x.value for x in diagnostics],6),flush=True)
  print("sizes",[(int(n),round(w,4))for n,w in zip(ni,artifacts[3].value)if w>.0001])
  np.save("liftq.npy",lifted.value)
  np.savez("newjoint"+os.getenv("MODE","0")+".npz",p0=T0[:,1:]@extra.value+T0[:,0],p=probs.value,labels=ni,b=artifacts[3].value,R=artifacts[2].value,Y=artifacts[0].value,Z=artifacts[1].value,cycles=cyc.value)
  report(probs.value)
if __name__=='__main__':test(*map(int,sys.argv[1:]))
